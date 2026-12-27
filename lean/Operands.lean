import Window

namespace DotDesign

def rawSubnormal (neg : Bool) (frac fb : Nat) (emin : Int) : Dyadic :=
  ⟨⟨neg,frac⟩, emin-fb⟩

def normalizedSubnormal (neg : Bool) (frac fb : Nat) (emin : Int) : Dyadic :=
  (rawSubnormal neg frac fb emin).lift (fb-frac.log2)

/-- A nonzero raw fraction has a unique leading bit. Left justification sets
bit fb, compensates the exponent, and preserves the signed value on every
common exact lattice. -/
theorem subnormal_normalization (s : Bool) (f fb : Nat) (emin : Int)
    (nz : f ≠ 0) (sub : f < 2^fb) :
    let y := normalizedSubnormal s f fb emin
    2^fb ≤ y.coeff.mag ∧ y.coeff.mag < 2^(fb+1) ∧
    y.unit + (y.coeff.mag.log2 : Int) = emin - ((fb-f.log2 : Nat) : Int) ∧
    ∀ o ≤ y.unit, y.atTick o = (rawSubnormal s f fb emin).atTick o := by
  have hj := (Nat.log2_lt nz).2 sub
  have hlo := Nat.log2_self_le nz
  have hhi : f < 2^(f.log2+1) := (Nat.log2_lt nz).1 (by omega)
  have low := Nat.mul_le_mul_right (2^(fb-f.log2)) hlo
  have high := Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos (fb-f.log2))
  rw [← Nat.pow_add, show f.log2+(fb-f.log2) = fb by omega] at low
  rw [← Nat.pow_add, show f.log2+1+(fb-f.log2) = fb+1 by omega] at high
  have hn : f*2^(fb-f.log2) ≠ 0 := by have := Nat.two_pow_pos fb; omega
  have ht := (Nat.le_log2 hn).2 low
  have hb := (Nat.log2_lt hn).2 high
  refine ⟨low,high,?_,fun o ho => lift_value _ _ _ ho⟩
  change emin - ↑fb - ↑(fb-f.log2) + ↑((f*2^(fb-f.log2)).log2) = _
  omega

def Dyadic.prod (a b : Dyadic) : Dyadic :=
  ⟨⟨a.coeff.neg ^^ b.coeff.neg, a.coeff.mag*b.coeff.mag⟩, a.unit+b.unit⟩

theorem product_sign_value (a b : Dyadic) :
    (a.prod b).coeff.neg = (a.coeff.neg ^^ b.coeff.neg) ∧
    (a.prod b).coeff.value = a.coeff.value * b.coeff.value := by
  refine ⟨rfl,?_⟩
  cases ha : a.coeff.neg <;> cases hb : b.coeff.neg <;>
    simp [Dyadic.prod, Term.value, ha, hb, Int.mul_neg, Int.neg_mul]

inductive Mode | rne | rtz | rdn | rup | rmm | rod deriving DecidableEq, Repr

def exactTotal (a b c : Term) := a.value+b.value+c.value

def zeroSign (a b c : Term) (rm : Mode) : Bool :=
  if a.mag = 0 ∧ b.mag = 0 ∧ c.mag = 0 ∧ a.neg = b.neg ∧ b.neg = c.neg
  then a.neg else decide (rm = .rdn)

def resultSign (a b c : Term) (rm : Mode) : Bool :=
  if exactTotal a b c = 0 then zeroSign a b c rm else decide (exactTotal a b c < 0)

theorem zero_products_sign (a b c d : Dyadic) (e : Term) (rm : Mode)
    (p0 : a.coeff.mag = 0 ∨ b.coeff.mag = 0) (q0 : c.coeff.mag = 0 ∨ d.coeff.mag = 0)
    (ez : e.mag = 0) :
    resultSign (a.prod b).coeff (c.prod d).coeff e rm =
      (if (a.coeff.neg ^^ b.coeff.neg) = (c.coeff.neg ^^ d.coeff.neg) ∧
          (c.coeff.neg ^^ d.coeff.neg) = e.neg then e.neg else decide (rm = .rdn)) := by
  have hp : (a.prod b).coeff.mag = 0 := Nat.mul_eq_zero.mpr p0
  have hq : (c.prod d).coeff.mag = 0 := Nat.mul_eq_zero.mpr q0
  simp only [resultSign, exactTotal, Term.value, hp, hq, ez, Int.natCast_zero, Int.neg_zero,
    ite_self, Int.add_zero, if_pos rfl, zeroSign, true_and]
  simp only [Dyadic.prod]
  by_cases he : (a.coeff.neg ^^ b.coeff.neg) = (c.coeff.neg ^^ d.coeff.neg) ∧
      (c.coeff.neg ^^ d.coeff.neg) = e.neg
  · simp only [if_pos he]; exact he.1.trans he.2
  · simp [he]

theorem cancellation_sign (a b c : Term) (rm : Mode) (hz : exactTotal a b c = 0)
    (nz : a.mag ≠ 0 ∨ b.mag ≠ 0 ∨ c.mag ≠ 0) :
    resultSign a b c rm = decide (rm = .rdn) := by
  simp only [resultSign,hz,if_pos rfl,zeroSign]
  rcases nz with h | h | h <;> simp [h]

theorem nonzero_sign (a b c : Term) (rm : Mode) (nz : exactTotal a b c ≠ 0) :
    resultSign a b c rm = decide (exactTotal a b c < 0) := by simp [resultSign,nz]

/-- Round an unsigned magnitude to nearest-even on the destination subnormal grid. -/
def nearestMagnitude (n grid : Nat) : Nat :=
  let q := n/grid
  let r := n%grid
  if 2*r > grid ∨ (2*r = grid ∧ q%2 = 1) then q+1 else q

theorem tiny_rounded_zero (a b c : Term) (u : Nat)
    (nz : exactTotal a b c ≠ 0) (tiny : 2*(exactTotal a b c).natAbs < 2^u) :
    nearestMagnitude (exactTotal a b c).natAbs (2^u) = 0 ∧
    resultSign a b c .rne = decide (exactTotal a b c < 0) := by
  refine ⟨?_,nonzero_sign _ _ _ _ nz⟩
  have lt : (exactTotal a b c).natAbs < 2^u := by omega
  simp [nearestMagnitude, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, Nat.not_lt_of_ge (Nat.le_of_lt tiny)]

set_option exponentiation.threshold 512 in
-- ±1 tick of 2^-266, surviving cancellation of ±1 in BF16→FP32.
example : nearestMagnitude 1 (2^117) = 0 ∧
    resultSign ⟨false,2^266⟩ ⟨true,1⟩ ⟨true,2^266⟩ .rne = true ∧
    resultSign ⟨false,2^266⟩ ⟨false,1⟩ ⟨true,2^266⟩ .rne = false := by decide

end DotDesign
