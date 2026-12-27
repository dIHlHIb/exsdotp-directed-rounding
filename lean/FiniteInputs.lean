import FiniteDispatch
namespace DotDesign.Raw
open Packer

inductive PairId | e4Half | e5Half | e4Bfloat | e5Bfloat | halfSingle | bfloatSingle
  deriving Repr, DecidableEq

def PairId.source : PairId → Scalar
  | .e4Half | .e4Bfloat => ⟨4,3⟩
  | .e5Half | .e5Bfloat => ⟨5,2⟩
  | .halfSingle => ⟨5,10⟩
  | .bfloatSingle => ⟨8,7⟩
def PairId.dest : PairId → Scalar
  | .e4Half | .e5Half => ⟨5,10⟩
  | .e4Bfloat | .e5Bfloat => ⟨8,7⟩
  | .halfSingle | .bfloatSingle => ⟨8,23⟩
def PairId.pack : PairId → Format
  | .e4Half | .e5Half => fp16
  | .e4Bfloat | .e5Bfloat => bf16
  | .halfSingle | .bfloatSingle => fp32
def PairId.origin : PairId → Int
  | .e4Half | .e5Half => -45
  | .e4Bfloat | .e5Bfloat => -143
  | .halfSingle | .bfloatSingle => -291

/-- Rebase the coarsest physical lattice onto the same tick as the packer.
The q, first-normal, upper virtual binade and sign bit match the encoding. -/
theorem packer_origins (k : PairId) :
    k.origin+(k.pack.q:Int)=k.dest.least ∧
    k.origin+(k.pack.first:Int)=1-(k.dest.bias:Int) ∧
    k.origin+(k.pack.limit:Int)=k.dest.bias+1 ∧ k.pack.signBit=k.dest.signBit ∧
    k.origin + (k.pack.p:Int)+1 ≤ min (2*k.source.least) k.dest.least ∧
    2*(k.source.fb+1)≤k.pack.p ∧ k.dest.fb+1=k.pack.p ∧
    k.pack.p≤24 ∧ 2≤k.pack.q ∧ 0<k.pack.fb := by cases k <;> decide

theorem rebase_ticks (x : Dyadic) (coarse fine : Int) (order : fine≤coarse) (exactAt : coarse≤x.unit) :
    (ticks x fine).mag=(ticks x coarse).mag*2^(coarse-fine).toNat := by
  have shift : (x.unit-fine).toNat=(x.unit-coarse).toNat+(coarse-fine).toNat := by omega
  simp [ticks,wire,Wire.term,shift,Nat.pow_add,Nat.mul_assoc]

theorem physical_to_packer (k : PairId) (x : Dyadic)
    (grid : min (2*k.source.least) k.dest.least ≤ x.unit) :
    let B := min (2*k.source.least) k.dest.least
    (ticks x k.origin).mag = (ticks x B).mag*2^(B-k.origin).toNat := by
  have := (packer_origins k).2.2.2.2.1
  exact rebase_ticks _ _ _ (by omega) grid

theorem half32_rebase (x : Dyadic) (grid : -174 ≤ x.unit) :
    (ticks x PairId.halfSingle.origin).mag = (ticks x (-174)).mag*2^117 :=
  rebase_ticks x (-174) (-291) (by decide) grid

private theorem coefficient_bound (f : Scalar) (w : Nat) : (scalarSpec f w).coeff.mag<2^(f.fb+1) := by
  have frac : fraction f w < 2^f.fb := Nat.mod_lt _ (Nat.two_pow_pos _)
  change FP32Ranges.sig _ _ _ < _
  unfold FP32Ranges.sig; rw [Nat.pow_succ]; split <;> omega

private theorem stripped_le (x : Dyadic) : (normalize x).coeff.mag≤x.coeff.mag := by
  have h := (strip_spec x.coeff.mag).1
  have pos := Nat.le_mul_of_pos_right (strip x.coeff.mag).1 (Nat.two_pow_pos (strip x.coeff.mag).2)
  unfold normalize; split <;> dsimp only <;> omega

private theorem scalar_scale (f : Scalar) (w : Nat) : f.least≤(scalarSpec f w).unit := by
  unfold Scalar.least scalarSpec FP32Ranges.scale; dsimp only; omega

def productWire (k : PairId) (x y : Nat) :=
  wire ((unpack k.source x).prod (unpack k.source y)) k.origin
def accumulatorWire (k : PairId) (w : Nat) := wire (unpack k.dest w) k.origin

def specProduct (k : PairId) (x y : Nat) :=
  ticks ((scalarSpec k.source x).prod (scalarSpec k.source y)) k.origin
def specAccumulator (k : PairId) (w : Nat) := ticks (scalarSpec k.dest w) k.origin

private theorem productGeometry (k : PairId) (x y : Nat) :
    k.origin+(k.pack.p:Int)+1 ≤ (scalarSpec k.source x).unit+(scalarSpec k.source y).unit := by
  have h := (packer_origins k).2.2.2.2.1
  have a := scalar_scale k.source x; have b := scalar_scale k.source y; omega

private theorem accumulatorGeometry (k : PairId) (w : Nat) :
    k.origin+(k.pack.p:Int)+1 ≤ (scalarSpec k.dest w).unit := by
  have h := (packer_origins k).2.2.2.2.1
  have a := scalar_scale k.dest w; omega

theorem rawProductSlot (k : PairId) (x y : Nat) :
    let w := productWire k x y
    w.term=specProduct k x y ∧ w.neg=(negative k.source x ^^ negative k.source y) ∧
    (w.n=0 ∨ w.n%2=1) ∧ w.n<2^k.pack.p ∧ Ready k.pack.p w.term := by
  let a := scalarSpec k.source x
  let b := scalarSpec k.source y
  let u := (a.unit+b.unit-k.origin).toNat
  have pad : k.origin+(k.pack.p:Int)+1 ≤ a.unit+b.unit := productGeometry k x y
  have eqn : (productWire k x y).term=specProduct k x y :=
    product_ticks a b _ (by omega)
  have ratio := (packer_origins k).2.2.2.2.2.1
  have rawA : a.coeff.mag<2^(k.source.fb+1) := coefficient_bound _ _
  have rawB : b.coeff.mag<2^(k.source.fb+1) := coefficient_bound _ _
  have wa := Nat.lt_of_le_of_lt (stripped_le a) rawA
  have wb := Nat.lt_of_le_of_lt (stripped_le b) rawB
  have bound := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt wa))
    (Nat.mul_lt_mul_of_pos_left wb (Nat.two_pow_pos (k.source.fb+1)))
  dsimp only
  refine ⟨eqn,?_,?_,?_,?_⟩
  · change ((normalize a).coeff.neg ^^ (normalize b).coeff.neg)=_
    rw [normalize_sign,normalize_sign]; rfl
  · change (normalize a).coeff.mag*(normalize b).coeff.mag=0 ∨
        ((normalize a).coeff.mag*(normalize b).coeff.mag)%2=1
    rcases normalize_odd a with h|h
    · exact Or.inl (by rw [h,Nat.zero_mul])
    rcases normalize_odd b with j|j
    · exact Or.inl (by rw [j,Nat.mul_zero])
    · exact Or.inr (by rw [Nat.mul_mod,h,j])
  · change (normalize a).coeff.mag*(normalize b).coeff.mag < _
    have cap : 2^(k.source.fb+1)*2^(k.source.fb+1) ≤ 2^k.pack.p := by
      rw [←Nat.pow_add]; apply Nat.pow_le_pow_right (by decide); omega
    exact Nat.lt_of_lt_of_le bound cap
  · rw [eqn]; intro nz
    change a.coeff.mag*b.coeff.mag*2^u≠0 at nz
    have na : a.coeff.mag≠0 := fun h => nz (by simp [h])
    have nb : b.coeff.mag≠0 := fun h => nz (by simp [h])
    have top := scaled_log2 (a.coeff.mag*b.coeff.mag) u (Nat.mul_ne_zero na nb)
    change Slot _ (a.coeff.mag*b.coeff.mag*2^u).log2 _ ∧ _ ≤ (a.coeff.mag*b.coeff.mag*2^u).log2
    rw [top]
    refine ⟨product_slot _ _ _ _ _ _ na nb rawA rawB ratio,?_⟩
    dsimp [u]; omega

theorem rawAccumulatorSlot (k : PairId) (w : Nat) :
    let v := accumulatorWire k w
    v.term=specAccumulator k w ∧ v.neg=negative k.dest w ∧
    (v.n=0 ∨ v.n%2=1) ∧ v.n<2^k.pack.p ∧ Ready k.pack.p v.term := by
  let a := scalarSpec k.dest w
  let u := (a.unit-k.origin).toNat
  have pad : k.origin+(k.pack.p:Int)+1≤a.unit := accumulatorGeometry k w
  have eqn : (accumulatorWire k w).term=specAccumulator k w := normalized_ticks a _ (by omega)
  have size : a.coeff.mag<2^k.pack.p := by
    rw [←(packer_origins k).2.2.2.2.2.2.1]; exact coefficient_bound _ _
  refine ⟨eqn,normalize_sign a,normalize_odd a,Nat.lt_of_le_of_lt (stripped_le a) size,?_⟩
  rw [eqn]; intro nz
  change a.coeff.mag*2^u≠0 at nz
  have na : a.coeff.mag≠0 := fun h => nz (by simp [h])
  change Slot _ (a.coeff.mag*2^u).log2 _ ∧ _ ≤ (a.coeff.mag*2^u).log2
  rw [scaled_log2 _ _ na]
  refine ⟨slot_of_coefficient _ _ _ _ na size,?_⟩
  dsimp [u]; omega

structure Words where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  deriving Repr, DecidableEq

def InDomain (k : PairId) (r : Words) : Prop :=
  FiniteWord k.source r.a ∧ FiniteWord k.source r.b ∧ FiniteWord k.source r.c ∧
  FiniteWord k.source r.d ∧ FiniteWord k.dest r.e
instance (k : PairId) (r : Words) : Decidable (InDomain k r) := by unfold InDomain; infer_instance

def wires (k : PairId) (r : Words) : Triple Wire :=
  ⟨productWire k r.a r.b,productWire k r.c r.d,accumulatorWire k r.e⟩

def rawOracle (k : PairId) (rm : Mode) (r : Words) : Output :=
  neighbourResult k.pack rm ⟨specProduct k r.a r.b,specProduct k r.c r.d,specAccumulator k r.e⟩

/-- Finite lane before exceptional dispatch. Original zero signs survive the sort. -/
def finiteLane (k : PairId) (rm : Mode) (r : Words) : Output :=
  let v := wires k r
  let t := (network Wire.less v).map Wire.term
  finiteWindow k.pack rm v.a.term v.b.term v.c.term (sortedExec t k.pack.p)

def evaluateFinite (k : PairId) (rm : Mode) (r : Words) : Option Output :=
  if InDomain k r then some (finiteLane k rm r) else none

private theorem packed_network (f : Format) (rm : Mode) (v : Triple Wire)
    (fine : 2≤f.q) (fb : 0<f.fb) (fit : ∀ x∈v.items, x.n<2^32)
    (ready : ∀ x∈(v.map Wire.term).items, Ready f.p x) :
    let input := v.map Wire.term
    let t := (network Wire.less v).map Wire.term
    finiteWindow f rm input.a input.b input.c (sortedExec t f.p)=neighbourResult f rm input := by
  dsimp only; rw [wire_network v fit]
  let input := v.map Wire.term
  let t := network lessTerm input
  obtain ⟨keep,ab,bc⟩ := stableSortInputs input
  have rdy : ∀ x∈t.items, Ready f.p x := fun x h => ready x (keep.perm.mem_iff.mpr h)
  have sorted := zeroBypassDispatch f rm t fine fb ab bc rdy
  have sum : input.total=t.total := keep.sum
  have zero : input.zero rm=t.zero rm := keep.zero rm
  have signs : finiteWindow f rm input.a input.b input.c (sortedExec t f.p) =
        finiteWindow f rm t.a t.b t.c (sortedExec t f.p) := by
    unfold finiteWindow; split
    · change Output.mk (signedWord _ (input.zero rm) 0) _ = _
      rw [zero]; rfl
    · rfl
  change finiteWindow f rm input.a input.b input.c (sortedExec t f.p)=neighbourResult f rm input
  rw [signs,sorted]
  unfold neighbourResult; simp only [sum,zero]

theorem raw_finite_correct (k : PairId) (rm : Mode) (r : Words) (finite : InDomain k r) :
    evaluateFinite k rm r=some (rawOracle k rm r) := by
  obtain ⟨ea,_,_,sa,ra⟩ := rawProductSlot k r.a r.b
  obtain ⟨eb,_,_,sb,rb⟩ := rawProductSlot k r.c r.d
  obtain ⟨ec,_,_,sc,rc⟩ := rawAccumulatorSlot k r.e
  have ⟨_,_,_,_,_,_,_,width,fine,fb⟩ := packer_origins k
  have cap := Nat.pow_le_pow_right (by decide : 0<2) (show k.pack.p≤32 by omega)
  let v := wires k r
  have fit : ∀ x∈v.items, x.n<2^32 := by
    intro x mem; simp only [v,wires,Triple.items,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h <;> subst x
    · exact Nat.lt_of_lt_of_le sa cap
    · exact Nat.lt_of_lt_of_le sb cap
    · exact Nat.lt_of_lt_of_le sc cap
  have ready : ∀ x∈(v.map Wire.term).items, Ready k.pack.p x := by
    intro x mem; simp only [v,wires,Triple.map,Triple.items,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h <;> subst x <;> assumption
  have inputs : v.map Wire.term=⟨specProduct k r.a r.b,specProduct k r.c r.d,specAccumulator k r.e⟩ := by
    simp only [v,wires,Triple.map,ea,eb,ec]
  have result := packed_network k.pack rm v fine fb fit ready
  simp only [evaluateFinite,finite,if_true,Option.some.injEq]
  exact result.trans (congrArg (neighbourResult k.pack rm) inputs)

/-- Factor the tick value of a signed product across two operand origins
whose sum is the destination tick origin. -/
theorem product_at_origins (a b : Dyadic) (i j : Int) (fa : i≤a.unit) (fb : j≤b.unit) :
    (a.prod b).atTick (i+j)=a.atTick i*b.atTick j := by
  have ex : (a.unit+b.unit-(i+j)).toNat=(a.unit-i).toNat+(b.unit-j).toNat := by omega
  unfold Dyadic.atTick
  rw [(product_sign_value a b).2]
  change a.coeff.value*b.coeff.value * ↑(2^(a.unit+b.unit-(i+j)).toNat : Nat) = _
  rw [ex,Nat.pow_add,Int.natCast_mul]; ac_rfl

def physicalProduct (k : PairId) (a b : Nat) : Int :=
  (scalarSpec k.source a).atTick k.source.least *
    (scalarSpec k.source b).atTick (k.origin-k.source.least)

def physicalSum (k : PairId) (r : Words) : Int :=
  physicalProduct k r.a r.b + physicalProduct k r.c r.d + (scalarSpec k.dest r.e).atTick k.origin

theorem product_is_multiplication (k : PairId) (a b : Nat) :
    (specProduct k a b).value=physicalProduct k a b := by
  have pad := (packer_origins k).2.2.2.2.1
  have fb := scalar_scale k.source b
  have t := product_at_origins (scalarSpec k.source a) (scalarSpec k.source b) k.source.least
    (k.origin-k.source.least) (scalar_scale k.source a) (by omega)
  rw [show k.source.least+(k.origin-k.source.least)=k.origin by omega] at t
  exact (tick_value _ _).trans t

/-- Zero flags and sign come from the unsorted raw contributions. For a
nonzero total the oracle receives the direct sum of two signed products. -/
def physicalAnswer (k : PairId) (rm : Mode) (r : Words) : Output :=
  let z := physicalSum k r
  if z=0 then ⟨signedWord k.pack (zeroSign (specProduct k r.a r.b) (specProduct k r.c r.d)
    (specAccumulator k r.e) rm) 0,0⟩ else decodedPack k.pack rm (decide (z<0)) z.natAbs

theorem raw_words_to_neighbours (k : PairId) (rm : Mode) (r : Words) (fin : InDomain k r) :
    evaluateFinite k rm r=some (physicalAnswer k rm r) := by
  rw [raw_finite_correct k rm r fin]
  unfold rawOracle neighbourResult Triple.total exactTotal Triple.zero physicalAnswer physicalSum
  dsimp only
  rw [product_is_multiplication,product_is_multiplication]
  have acc : (specAccumulator k r.e).value=(scalarSpec k.dest r.e).atTick k.origin := tick_value _ _
  rw [acc]

def PairCorrect (k : PairId) := ∀ r rm, InDomain k r →
  evaluateFinite k rm r=some (physicalAnswer k rm r)

theorem six_raw_formats :
    PairCorrect .e4Half ∧ PairCorrect .e5Half ∧ PairCorrect .e4Bfloat ∧ PairCorrect .e5Bfloat ∧
    PairCorrect .halfSingle ∧ PairCorrect .bfloatSingle := by
  repeat' constructor
  all_goals intro r m h; exact raw_words_to_neighbours _ m r h

end DotDesign.Raw
