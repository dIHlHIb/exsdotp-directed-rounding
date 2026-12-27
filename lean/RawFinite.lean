import FP32Ranges
import PackerChecks

namespace DotDesign.Raw

/-- Repeated exact division by two, the mathematical action of countr_zero.
At zero both outputs are zero. -/
def strip (n : Nat) : Nat × Nat :=
  if h : n ≠ 0 ∧ n%2=0 then
    let a := strip (n/2)
    (a.1,a.2+1)
  else (n,0)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem strip_spec (n : Nat) :
    (strip n).1*2^(strip n).2=n ∧ (n=0 ∨ (strip n).1%2=1) := by
  rw [strip]
  split
  · rename_i h
    obtain ⟨v,o⟩ := strip_spec (n/2)
    have nz : n/2 ≠ 0 := by omega
    simp only [Nat.pow_succ,←Nat.mul_assoc,v]
    exact ⟨by omega,Or.inr (o.resolve_left nz)⟩
  · rename_i h
    simp only [Nat.pow_zero,Nat.mul_one,true_and]
    omega
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

structure Scalar where
  eb : Nat
  fb : Nat
  deriving DecidableEq, Repr

def Scalar.hidden (f : Scalar) := 2^f.fb
def Scalar.signBit (f : Scalar) := 2^f.eb*f.hidden
def Scalar.bias (f : Scalar) := 2^(f.eb-1)-1
def Scalar.least (f : Scalar) : Int := 1-(f.bias:Int)-f.fb

def magnitude (f : Scalar) (w : Nat) := w%f.signBit
def field (f : Scalar) (w : Nat) := magnitude f w/f.hidden
def fraction (f : Scalar) (w : Nat) := magnitude f w%f.hidden
def negative (f : Scalar) (w : Nat) := decide (f.signBit≤w)
def FiniteWord (f : Scalar) (w : Nat) := w<2*f.signBit ∧ field f w<2^f.eb-1
instance (f : Scalar) (w : Nat) : Decidable (FiniteWord f w) := by unfold FiniteWord; infer_instance

theorem raw_slices (f : Scalar) (w : Nat) (fits : w<2*f.signBit) :
    (negative f w).toNat=w/f.signBit ∧ field f w=w/f.hidden%2^f.eb ∧ fraction f w=w%f.hidden := by
  have p : 0<f.signBit := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  refine ⟨?_,Nat.mod_mul_left_div_self ..,Nat.mod_mul_left_mod ..⟩
  by_cases s : f.signBit≤w
  · have lo : 1≤w/f.signBit := (Nat.le_div_iff_mul_le p).2 (by omega)
    have hi := (Nat.div_lt_iff_lt_mul p).2 fits
    simp [negative,s]; omega
  · simp [negative,s,Nat.div_eq_of_lt (show w<f.signBit by omega)]

/-- Field-level specification, with the full coefficient at the scalar LSB. -/
def scalarSpec (f : Scalar) (w : Nat) : Dyadic :=
  ⟨⟨negative f w,FP32Ranges.sig (field f w) (fraction f w) f.fb⟩,
   FP32Ranges.scale (field f w) f.bias f.fb⟩

def normalize (x : Dyadic) : Dyadic :=
  if x.coeff.mag=0 then ⟨⟨x.coeff.neg,0⟩,0⟩ else
  let a := strip x.coeff.mag
  ⟨⟨x.coeff.neg,a.1⟩,x.unit+a.2⟩

def unpack (f : Scalar) (w : Nat) := normalize (scalarSpec f w)

theorem normalized_value (x : Dyadic) (origin : Int) (fine : origin ≤ x.unit) :
    (normalize x).atTick origin=x.atTick origin := by
  have v := (strip_spec x.coeff.mag).1
  by_cases z : x.coeff.mag=0
  · simp [normalize,z,Dyadic.atTick,Term.value]
  · have e : (x.unit+(strip x.coeff.mag).2-origin).toNat =
        (strip x.coeff.mag).2+(x.unit-origin).toNat := by omega
    simp only [normalize,if_neg z,Dyadic.atTick,Term.value,e,Nat.pow_add,Int.natCast_mul]
    have c := congrArg (fun a : Nat => (a : Int)) v
    simp only [Int.natCast_mul] at c
    cases x.coeff.neg <;> simp_all [←Int.mul_assoc,Int.neg_mul]

theorem normalize_sign (x : Dyadic) : (normalize x).coeff.neg=x.coeff.neg := by
  unfold normalize; split <;> rfl

theorem normalize_odd (x : Dyadic) :
    (normalize x).coeff.mag=0 ∨ (normalize x).coeff.mag%2=1 := by
  unfold normalize; split
  · exact Or.inl rfl
  · rename_i h; exact Or.inr ((strip_spec _).2.resolve_left h)

theorem normalize_zero (x : Dyadic) : (normalize x).coeff.mag=0 ↔ x.coeff.mag=0 := by
  unfold normalize; split
  · simp_all
  · rename_i h
    have o := (strip_spec x.coeff.mag).2.resolve_left h
    dsimp only; omega

/-- Integer weight of a nonzero leading one in physical, signed exponents. -/
theorem normalize_top (x : Dyadic) (nz : x.coeff.mag≠0) :
    (normalize x).unit+((normalize x).coeff.mag.log2:Int)=x.unit+(x.coeff.mag.log2:Int) := by
  have h := (strip_spec x.coeff.mag).1
  have o := (strip_spec x.coeff.mag).2.resolve_left nz
  have t := scaled_log2 (strip x.coeff.mag).1 (strip x.coeff.mag).2 (by omega)
  rw [h] at t
  simp only [normalize,if_neg nz]; omega

theorem rawFiniteDecode {f : Scalar} {w : Nat} (fin : FiniteWord f w) :
    w = (if negative f w then f.signBit else 0) + field f w*f.hidden + fraction f w ∧
    field f w < 2^f.eb-1 ∧ fraction f w < 2^f.fb ∧
    (unpack f w).coeff.neg=negative f w ∧
    ((unpack f w).coeff.mag=0 ↔ field f w=0 ∧ fraction f w=0) ∧
    ((unpack f w).coeff.mag=0 ∨ (unpack f w).coeff.mag%2=1) ∧
    (∀ origin ≤ (scalarSpec f w).unit, (unpack f w).atTick origin=(scalarSpec f w).atTick origin) ∧
    ((scalarSpec f w).coeff.mag≠0 →
      (unpack f w).unit+((unpack f w).coeff.mag.log2:Int)=
        (scalarSpec f w).unit+((scalarSpec f w).coeff.mag.log2:Int)) := by
  have v := Nat.div_add_mod (magnitude f w) f.hidden
  rw [Nat.mul_comm] at v
  have hs : 0<f.signBit := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hidden := Nat.two_pow_pos f.fb
  refine ⟨?_,fin.2,Nat.mod_lt _ hidden,normalize_sign _,?_,normalize_odd _,normalized_value _,normalize_top _⟩
  · change (magnitude f w/f.hidden)*f.hidden+magnitude f w%f.hidden = _ at v
    unfold field fraction negative
    by_cases sign : f.signBit≤w
    · have z : w%f.signBit=w-f.signBit := by
        rw [Nat.mod_eq_sub_mod sign,Nat.mod_eq_of_lt (by have := fin.1; omega)]
      simp only [sign,decide_true,if_true]; unfold magnitude at *; omega
    · have z : magnitude f w=w := Nat.mod_eq_of_lt (by omega)
      simp only [sign,decide_false,Bool.false_eq_true,if_false,Nat.zero_add]; omega
  · rw [unpack,normalize_zero]
    change FP32Ranges.sig _ _ _=0 ↔ _
    unfold FP32Ranges.sig; split <;> simp_all <;> omega

theorem subnormal_fields (f : Scalar) (w : Nat) (sub : field f w=0) :
    scalarSpec f w=rawSubnormal (negative f w) (fraction f w) f.fb (1-(f.bias:Int)) := by
  simp [scalarSpec,rawSubnormal,FP32Ranges.sig,FP32Ranges.scale,sub]

theorem normal_fields (f : Scalar) (w : Nat) (normal : field f w≠0) :
    scalarSpec f w=⟨⟨negative f w,f.hidden+fraction f w⟩,(field f w:Int)-f.bias-f.fb⟩ := by
  have m : max (field f w) 1=field f w := Nat.max_eq_left (by omega)
  simp [scalarSpec,FP32Ranges.sig,FP32Ranges.scale,normal,m,Scalar.hidden]

/-- Coefficient and exponent pairs on a common tick origin. -/
structure Wire where
  neg : Bool
  n : Nat
  shift : Nat
  deriving DecidableEq, Repr

def Wire.term (x : Wire) : Term := ⟨x.neg,x.n*2^x.shift⟩
def wire (x : Dyadic) (o : Int) : Wire := ⟨x.coeff.neg,x.coeff.mag,(x.unit-o).toNat⟩
def ticks (x : Dyadic) (o : Int) : Term := (wire x o).term

theorem tick_value (x : Dyadic) (o : Int) : (ticks x o).value=x.atTick o := by
  cases s : x.coeff.neg <;> simp [ticks,wire,Wire.term,Dyadic.atTick,Term.value,s,Int.neg_mul]

theorem normalized_ticks (x : Dyadic) (o : Int) (fine : o≤x.unit) :
    ticks (normalize x) o=ticks x o := by
  have hv := normalized_value x o fine
  rw [←tick_value,←tick_value] at hv
  have s := normalize_sign x
  unfold ticks wire Wire.term at *
  cases sx : x.coeff.neg <;> simp_all [Term.value] <;> exact_mod_cast hv

/-- Multiplication uses the two stripped coefficients, adding their exponents. -/
theorem product_ticks (x y : Dyadic) (o : Int) (fine : o≤x.unit+y.unit) :
    ticks ((normalize x).prod (normalize y)) o=ticks (x.prod y) o := by
  have vx := (strip_spec x.coeff.mag).1
  have vy := (strip_spec y.coeff.mag).1
  by_cases zx : x.coeff.mag=0
  · by_cases zy : y.coeff.mag=0 <;> simp [ticks,wire,Wire.term,Dyadic.prod,normalize,zx,zy]
  by_cases zy : y.coeff.mag=0
  · simp [ticks,wire,Wire.term,Dyadic.prod,normalize,zx,zy]
  · have e : (x.unit+(strip x.coeff.mag).2 + (y.unit+(strip y.coeff.mag).2)-o).toNat =
        (strip x.coeff.mag).2 + (strip y.coeff.mag).2 + (x.unit+y.unit-o).toNat := by omega
    simp only [ticks,wire,Wire.term,Dyadic.prod,normalize,if_neg zx,if_neg zy,e,Nat.pow_add]
    congr 1
    calc
      _ = ((strip x.coeff.mag).1*2^(strip x.coeff.mag).2)*
          ((strip y.coeff.mag).1*2^(strip y.coeff.mag).2)*2^(x.unit+y.unit-o).toNat := by ac_rfl
      _ = _ := by rw [vx,vy]

end DotDesign.Raw
