import Sticky

namespace DotDesign

/-- A magnitude in integer ticks of one common (possibly negative) binary
exponent. The sign tag survives zero. -/
structure Term where
  neg : Bool
  mag : Nat
  deriving DecidableEq, Repr

def Term.value (x : Term) : Int := if x.neg then -(x.mag : Int) else x.mag

/-- Physical value is coeff.value times 2^unit. lift changes coordinates
to a grid k binary places finer, including when the exponent crosses zero. -/
structure Dyadic where
  coeff : Term
  unit : Int
  deriving DecidableEq, Repr

def Dyadic.lift (x : Dyadic) (k : Nat) : Dyadic :=
  ⟨⟨x.coeff.neg, x.coeff.mag * 2^k⟩, x.unit - k⟩

def Dyadic.atTick (x : Dyadic) (origin : Int) : Int :=
  x.coeff.value * (2^((x.unit-origin).toNat) : Nat)

theorem lift_value (x : Dyadic) (k : Nat) (origin : Int)
    (h : origin ≤ x.unit-k) : (x.lift k).atTick origin = x.atTick origin := by
  have he : (x.unit-origin).toNat = k + (x.unit-k-origin).toNat := by omega
  simp only [Dyadic.atTick, Dyadic.lift, he, Nat.pow_add, Term.value,
    Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int]
  cases x.coeff.neg <;> simp [Int.mul_assoc, Int.neg_mul]

def Term.plusOrdered (x y : Term) : Term :=
  ⟨x.neg, if x.neg = y.neg then x.mag + y.mag else x.mag - y.mag⟩

theorem ordered_sum_value (x y : Term) (h : y.mag ≤ x.mag) :
    (x.plusOrdered y).value = x.value + y.value := by
  rcases x with ⟨sx,a⟩; rcases y with ⟨sy,b⟩
  cases sx <;> cases sy <;> simp_all [Term.plusOrdered, Term.value] <;> omega

structure Window where
  neg : Bool
  head : Nat
  shift : Nat
  sticky : Bool
  deriving DecidableEq, Repr

/-- Mathematical specification on grid 2^u ticks: sign, floor and strict tail. -/
def windowAt (x : Term) (u : Nat) : Window :=
  ⟨x.neg, x.mag / 2^u, u, decide (x.mag % 2^u ≠ 0)⟩

def Window.coarsen (w : Window) (k : Nat) : Window :=
  ⟨w.neg, w.head / 2^k, w.shift+k, w.sticky || decide (w.head % 2^k ≠ 0)⟩

theorem coarsen_correct (x : Term) (u k : Nat) :
    (windowAt x u).coarsen k = windowAt x (u+k) := by
  obtain ⟨hq,hs⟩ := coarsen_window x.mag (2^u) (2^k) (Nat.two_pow_pos u)
  simp [Window.coarsen, windowAt, Nat.pow_add, hq, hs]

private theorem sub_floor (base a x : Nat) (hb : 0 < base) (dom : x ≤ base*a) :
    (base*a-x)/base = a - x/base - (if x%base = 0 then 0 else 1) ∧
    ((base*a-x)%base ≠ 0 ↔ x%base ≠ 0) ∧
    x/base + (if x%base = 0 then 0 else 1) ≤ a := by
  have hr := Nat.mod_lt x hb
  have ⟨hq,hs⟩ := subtract_window (base : Int) (a : Int) (↑(x/base)) (↑(x%base))
    (by omega) (by omega) (by omega)
  have recov : (base : Int)*(↑(x/base)) + ↑(x%base) = ↑x := by
    exact_mod_cast Nat.div_add_mod x base
  have hc : (↑(base*a-x) : Int) = (base : Int)*a-x := by
    rw [Int.ofNat_sub dom, Int.natCast_mul]
  rw [recov, ← hc, ← Int.ofNat_ediv] at hq
  rw [recov, ← hc, ← Int.ofNat_emod] at hs
  clear hc recov
  generalize x/base = b at *
  generalize (base*a-x)/base = q at *
  generalize (base*a-x)%base = remn at *
  generalize x%base = r at *
  by_cases hz : r = 0
  · have hz' : (↑r : Int) = 0 := by omega
    rw [if_pos hz'] at hq hs
    rw [if_pos hz]
    omega
  · have hz' : (↑r : Int) ≠ 0 := by omega
    rw [if_neg hz'] at hq hs
    rw [if_neg hz]
    omega

/-- A is the high operand's exact coefficient on the chosen grid. -/
def addHeads (sign : Bool) (A : Nat) (low : Window) : Window :=
  ⟨sign, if sign = low.neg then A + low.head
         else A - low.head - (if low.sticky then 1 else 0),
    low.shift, low.sticky⟩

theorem heads_correct (sign : Bool) (A : Nat) (y : Term) (u : Nat)
    (dom : y.mag ≤ 2^u*A) :
    addHeads sign A (windowAt y u) =
      windowAt ((Term.mk sign (2^u*A)).plusOrdered y) u := by
  have hb := Nat.two_pow_pos u
  obtain ⟨hq,hs,_⟩ := sub_floor (2^u) A y.mag hb dom
  by_cases same : sign = y.neg
  · simp [addHeads, windowAt, Term.plusOrdered, same,
      Nat.add_comm (2^u*A) y.mag, Nat.add_mul_div_left _ _ hb, Nat.add_comm]
  · simp [addHeads, windowAt, Term.plusOrdered, same, hq, hs]

/-- Full signed two-term operation on a prior fine window. The returned tag
orients the exact sum even if its head is zero and the tail is nonzero. -/
theorem signed_alignment (x y : Term) (w : Window) (u k : Nat)
    (prior : w = windowAt y u) (integral : 2^(u+k) ∣ x.mag) (dom : y.mag ≤ x.mag) :
    addHeads x.neg (x.mag/2^(u+k)) (w.coarsen k) = windowAt (x.plusOrdered y) (u+k) ∧
    (x.plusOrdered y).value = x.value + y.value := by
  subst w
  rw [coarsen_correct]
  have hr := Nat.mul_div_cancel' integral
  refine ⟨?_, ordered_sum_value x y dom⟩
  have step := heads_correct x.neg (x.mag/2^(u+k)) y (u+k) (by simpa [hr] using dom)
  simpa [hr] using step

end DotDesign
