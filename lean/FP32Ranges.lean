import Alignment

namespace DotDesign.FP32Ranges
open DotDesign

-- The exact BF16 maximum occupies 523 physical lattice bits.
set_option exponentiation.threshold 1024

def sig (ef frac fb : Nat) := if ef=0 then frac else 2^fb+frac
def scale (ef bias fb : Nat) : Int := (↑(max ef 1) : Int)-bias-fb

private theorem sig_bound (ef frac fb : Nat) (raw : frac<2^fb) :
    sig ef frac fb < 2^(fb+1) := by
  unfold sig; rw [Nat.pow_succ]; split <;> omega

/-- A Slot for the exact product on the padded common lattice, with its
physical leading position measured from the actual signed origin. -/
def ProductLayout (s : Bool) (a b : Nat) (power origin lo hi : Int) : Prop :=
  let u := (power-origin).toNat
  let t := u+(a*b).log2
  Slot ⟨s,(a*b)*2^u⟩ t 24 ∧ 25 ≤ t ∧ lo ≤ origin+t ∧ origin+t ≤ hi

private theorem place_product (s : Bool) (a b q : Nat) (power origin lo hi : Int)
    (az : a≠0) (bz : b≠0) (aw : a<2^q) (bw : b<2^q) (expand : 2*q ≤ 24)
    (pad : origin+25 ≤ power) (lower : lo ≤ power) (upper : power+2*(q:Int)-1 ≤ hi) :
    ProductLayout s a b power origin lo hi := by
  have nz := Nat.mul_ne_zero az bz
  have m := Nat.mul_lt_mul_of_pos_right aw (Nat.pos_of_ne_zero bz)
  have n := Nat.mul_le_mul_left (2^q) (Nat.le_of_lt bw)
  rw [← Nat.pow_add] at n
  have logBound := (Nat.log2_lt nz).2 (Nat.lt_of_lt_of_le m n)
  refine ⟨product_slot s a b _ q 24 az bz aw bw expand,?_,?_,?_⟩ <;> omega

theorem fp16_product (s : Bool) (x y f g : Nat) (ex : x<31) (ey : y<31)
    (fx : f<1024) (fy : g<1024) (az : sig x f 10 ≠ 0) (bz : sig y g 10 ≠ 0) :
    ProductLayout s (sig x f 10) (sig y g 10) (scale x 15 10 + scale y 15 10)
      (-174) (-48) 31 := by
  apply place_product _ _ _ 11 _ _ _ _ az bz (sig_bound x f 10 fx) (sig_bound y g 10 fy) (by decide)
  all_goals unfold scale; omega

theorem bf16_product (s : Bool) (x y f g : Nat) (ex : x<255) (ey : y<255)
    (fx : f<128) (fy : g<128) (az : sig x f 7 ≠ 0) (bz : sig y g 7 ≠ 0) :
    ProductLayout s (sig x f 7) (sig y g 7) (scale x 127 7 + scale y 127 7)
      (-291) (-266) 255 := by
  apply place_product _ _ _ 8 _ _ _ _ az bz (sig_bound x f 7 fx) (sig_bound y g 7 fy) (by decide)
  all_goals unfold scale; omega

theorem accumulator (s : Bool) (e f : Nat) (ef : e<255) (frac : f<2^23)
    (nz : sig e f 23 ≠ 0) (origin : Int) (padded : origin ≤ -174) :
    let n := sig e f 23
    let u := (scale e 127 23-origin).toNat
    let t := u+n.log2
    Slot ⟨s,n*2^u⟩ t 24 ∧ 25 ≤ t ∧ (-149:Int) ≤ origin+t ∧ origin+t ≤ 127 := by
  have sz := sig_bound e f 23 frac
  have top := (Nat.log2_lt nz).2 sz
  have lower : -149 ≤ scale e 127 23 := by unfold scale; omega
  have upper : scale e 127 23 ≤ 104 := by unfold scale; omega
  refine ⟨slot_of_coefficient _ _ _ _ nz sz,?_,?_,?_⟩ <;> omega

/-- Exact powers and magnitudes on the physical lattice B (without padding).
Upper bounds follow by monotonicity in each coefficient and each shift. -/
theorem tick_bound (n cap u maxU : Nat) (hn : n ≤ cap) (hu : u ≤ maxU) :
    n*2^u ≤ cap*2^maxU := Nat.mul_le_mul hn (Nat.pow_le_pow_right (by decide) hu)

private theorem sum_cap (a b c : Term) (P E : Nat)
    (aP : a.mag ≤ P) (bP : b.mag ≤ P) (cE : c.mag ≤ E) :
    (exactTotal a b c).natAbs ≤ 2*P+E := by
  have val (t : Term) : t.value.natAbs = t.mag := by
    cases t with | mk s n => cases s <;> simp [Term.value]
  have h := Int.natAbs_add_le a.value b.value
  have k := Int.natAbs_add_le (a.value+b.value) c.value
  rw [val a,val b] at h
  rw [val c] at k
  unfold exactTotal; omega

def maxProductTicks (E bias fb : Nat) (B : Int) :=
  (2^(fb+1)-1)^2 * 2^(2*scale E bias fb-B).toNat

def maxAccTicks (B : Int) := (2^24-1) * 2^(104-B).toNat

theorem finite_product_ticks (x y f g E bias fb : Nat) (B : Int) (ex : x≤E) (ey : y≤E)
    (fx : f<2^fb) (fy : g<2^fb) :
    sig x f fb * sig y g fb * 2^(scale x bias fb+scale y bias fb-B).toNat ≤
      maxProductTicks E bias fb B := by
  have ax := sig_bound x f fb fx
  have ay := sig_bound y g fb fy
  apply tick_bound
  · rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  · unfold scale; omega

theorem finite_acc_ticks (e f : Nat) (B : Int) (ex : e<255) (fx : f<2^23) :
    sig e f 23 * 2^(scale e 127 23-B).toNat ≤ maxAccTicks B := by
  have ax := sig_bound e f 23 fx
  apply tick_bound
  · omega
  · unfold scale; omega

def halfP := maxProductTicks 30 15 10 (-149)
def halfE := maxAccTicks (-149)
def bfP := maxProductTicks 254 127 7 (-266)
def bfE := maxAccTicks (-266)

theorem max_binades :
    2^(127+149) ≤ 2*halfP+halfE ∧ 2*halfP+halfE < 2^(128+149) ∧
    2^(256+266) ≤ 2*bfP+bfE ∧ 2*bfP+bfE < 2^(257+266) := by decide

private theorem top_interval (a b c : Term) (P E : Nat) (base top : Int)
    (aP : a.mag ≤ P) (bP : b.mag ≤ P) (cE : c.mag ≤ E)
    (order : base ≤ top) (cap : 2*P+E < 2^(top+1-base).toNat)
    (nz : exactTotal a b c ≠ 0) :
    base ≤ base+(exactTotal a b c).natAbs.log2 ∧ base+(exactTotal a b c).natAbs.log2 ≤ top := by
  have nonzero : (exactTotal a b c).natAbs ≠ 0 := fun h => nz (Int.natAbs_eq_zero.mp h)
  have := (Nat.log2_lt nonzero).2 (Nat.lt_of_le_of_lt (sum_cap a b c P E aP bP cE) cap)
  omega

theorem half_sum (a b c : Term) (aP : a.mag ≤ halfP) (bP : b.mag ≤ halfP) (cE : c.mag ≤ halfE)
    (nz : exactTotal a b c ≠ 0) :
    let t := (-149:Int)+(exactTotal a b c).natAbs.log2;
    -149 ≤ t ∧ t ≤ 127 :=
  top_interval _ _ _ _ _ _ _ aP bP cE (by decide) max_binades.2.1 nz

theorem bf_sum (a b c : Term) (aP : a.mag ≤ bfP) (bP : b.mag ≤ bfP) (cE : c.mag ≤ bfE)
    (nz : exactTotal a b c ≠ 0) :
    let t := (-266:Int)+(exactTotal a b c).natAbs.log2;
    -266 ≤ t ∧ t ≤ 256 :=
  top_interval _ _ _ _ _ _ _ aP bP cE (by decide) max_binades.2.2.2 nz

def SignedFits (n : Int) (bits : Nat) := -(2^(bits-1) : Int) ≤ n ∧ n < 2^(bits-1)

/-- A sorter compares two distinct operand positions. Only one can be the
FP32 accumulator. Bound all three differences before sign reversal. -/
def InputSpread (lo hi span : Int) : Prop :=
  ∀ x y e : Int, lo ≤ x → x ≤ hi → lo ≤ y → y ≤ hi → -149 ≤ e → e ≤ 127 →
    -span ≤ x-y ∧ x-y ≤ span ∧ -span ≤ x-e ∧ x-e ≤ span ∧ -span ≤ y-e ∧ y-e ≤ span

theorem input_spreads : InputSpread (-48) 31 180 ∧ InputSpread (-266) 255 521 := by
  constructor <;> intro x y e hx hX hy hY he hE <;> omega

def FieldBounds (base top : Int) (absoluteBits diffBits : Nat) (span : Int) : Prop :=
  (∀ t width : Int, base ≤ t → t ≤ top → 24 ≤ width → width ≤ 26 →
      base-25 ≤ t+1-width ∧ t+1-width ≤ top-23) ∧
  (∀ x y : Int, base-25 ≤ x → x ≤ top+1 → base-25 ≤ y → y ≤ top+1 →
      SignedFits x absoluteBits ∧ -span ≤ x-y ∧ x-y ≤ span ∧ SignedFits (x-y) diffBits)

theorem fp32_fields : FieldBounds (-149) 127 9 10 302 ∧ FieldBounds (-266) 256 10 11 548 := by
  constructor <;> constructor
  all_goals intros; try unfold SignedFits
  all_goals omega

theorem shift_cap (head delta : Nat) (sticky : Bool) (fits : head<2^26) :
    (head/2^delta, sticky || decide (head%2^delta ≠ 0)) =
    (head/2^(min delta 26), sticky || decide (head%2^(min delta 26) ≠ 0)) := by
  by_cases d : delta ≤ 26
  · rw [Nat.min_eq_left d]
  · have big := Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) (show 26 ≤ delta by omega))
    simp [Nat.min_eq_right (show 26 ≤ delta by omega),Nat.div_eq_of_lt fits,Nat.div_eq_of_lt big,
      Nat.mod_eq_of_lt fits,Nat.mod_eq_of_lt big]

theorem left_shift_bound (head delta : Nat) (nz : 0 < head) (fits : head*2^delta < 2^26) :
    delta ≤ 25 := by
  have lower := Nat.le_mul_of_pos_left (2^delta) nz
  have bound := Nat.lt_of_le_of_lt lower fits
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).1 bound
  omega

#print axioms fp16_product
#print axioms bf16_product
#print axioms accumulator
#print axioms finite_product_ticks
#print axioms finite_acc_ticks
#print axioms max_binades
#print axioms half_sum
#print axioms bf_sum
#print axioms input_spreads
#print axioms fp32_fields
#print axioms shift_cap
#print axioms left_shift_bound
end DotDesign.FP32Ranges
