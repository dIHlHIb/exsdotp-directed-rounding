import Std

namespace DotDesign

/-- Subtract a positive magnitude whose low residue is r. The retained head
borrows exactly when r is nonzero. Both conclusions refer to the exact input. -/
theorem subtract_window (base a b r : Int) (hb : 0 < base)
    (hr : 0 ≤ r) (hlt : r < base) :
    (base*a - (base*b+r)) / base = a-b-(if r=0 then 0 else 1) ∧
    (base*a - (base*b+r)) % base = (if r=0 then 0 else base-r) := by
  apply (Int.ediv_emod_unique hb).2
  by_cases h : r = 0
  · subst r
    simp [Int.mul_sub, hb]
  · simp only [if_neg h, Int.mul_sub, Int.mul_one]
    omega

/-- The floor after two right shifts is the floor after the combined shift.
The final sticky is the disjunction of the two discarded remainders.
base is the number of fine integer units in the first column. -/
theorem coarsen_window (x base factor : Nat) (hb : 0 < base) :
    x / (base*factor) = (x/base)/factor ∧
    (x % (base*factor) ≠ 0 ↔ x % base ≠ 0 ∨ (x/base) % factor ≠ 0) := by
  constructor
  · exact (Nat.div_div_eq_div_mul ..).symm
  · rw [Nat.mod_mul]
    have nz : base ≠ 0 := by omega
    simp [Nat.mul_eq_zero, nz] <;> omega

end DotDesign
