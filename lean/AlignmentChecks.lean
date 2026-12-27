import Alignment

open DotDesign

-- Tick = 2^-32, p = 11. Two opposite-side neighbours of the FP16 midpoint below 1.
example : threeWindow ⟨false,2^32⟩ ⟨true,2^20⟩ ⟨false,2^19⟩ 32 20 11 =
    ⟨false,4095,20,true⟩ := by decide
example : threeWindow ⟨false,2^32⟩ ⟨true,2^20⟩ ⟨true,2^19⟩ 32 20 11 =
    ⟨false,4094,20,true⟩ := by decide

private theorem numeral_top (n t : Nat) (nz : n≠0) (lo : 2^t ≤ n) (hi : n < 2^(t+1)) :
    n.log2 = t := by
  have := (Nat.le_log2 nz).2 lo
  have := (Nat.log2_lt nz).2 hi
  omega

-- Both ways a 13-bit leading partial reaches a same-sign final addition.
example : threeWindow ⟨false,7*2^30⟩ ⟨false,2^31+2^21⟩ ⟨false,2^30⟩ 32 31 11 =
    ⟨false,5121,21,false⟩ := by
  let x : Term := ⟨false,7*2^30+2^31+2^21⟩
  change finalExact x ⟨false,2^30⟩ 11 = _
  have h : x.mag.log2=33 := numeral_top _ _ (by decide +revert) (by decide +revert) (by decide +revert)
  simp only [finalExact,h]; clear h; dsimp only [x]; decide
example : threeWindow ⟨false,7*2^30⟩ ⟨true,2^30+2^20⟩ ⟨false,2^30⟩ 32 30 11 =
    ⟨false,7167,20,false⟩ := by
  let x : Term := ⟨false,7*2^30-(2^30+2^20)⟩
  change finalExact x ⟨false,2^30⟩ 11 = _
  have h : x.mag.log2=32 := numeral_top _ _ (by decide +revert) (by decide +revert) (by decide +revert)
  simp only [finalExact,h]; clear h; dsimp only [x]; decide

-- Cover the complete cancellation of the lower pair, with no sticky sent forward.
example : (threeWindow ⟨false,2^32⟩ ⟨true,2^14⟩ ⟨false,2^14⟩ 32 14 11).sticky =
    false := by decide

#print axioms three_window_correct
#print axioms signed_alignment
#print axioms leading_stage
#print axioms cancellation_below_third
#print axioms leading_carry
#print axioms leading_finish
#print axioms lower_geometry
#print axioms lower_stage
#print axioms lower_finish
#print axioms two_input_bypass
#print axioms whole_bypass
#print axioms wide_odd_iff
#print axioms slot_of_coefficient
#print axioms product_slot
#print axioms guard_available
#print axioms zero_head_iff
#print axioms subnormal_normalization
#print axioms product_sign_value
#print axioms zero_products_sign
#print axioms cancellation_sign
#print axioms tiny_rounded_zero
#print axioms finite_sign_refines
