import FiniteInputs

namespace DotDesign.Raw
open Packer
set_option exponentiation.threshold 1024

/-- A raw-word replay is a proposition about the lane, in every Mode. -/
def Replay (k : PairId) (r : Words) (want : Mode → Output) :=
  ∀ m, evaluateFinite k m r=some (want m)

private theorem positiveReplay (k : PairId) (r : Words) (t : Nat) (want : Mode → Output)
    (fin : InDomain k r) (sum : physicalSum k r=Int.ofNat (2^t))
    (ans : ∀ m, decodedPack k.pack m false (2^t)=want m) : Replay k r want := by
  intro m
  rw [raw_words_to_neighbours _ _ _ fin]
  have pos := Nat.two_pow_pos t
  have nz : Int.ofNat (2^t) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt pos)
  have sign : ¬Int.ofNat (2^t)<0 := Int.not_lt.mpr (Int.ofNat_nonneg _)
  simp only [physicalAnswer,sum,if_neg nz,sign,decide_false]
  exact congrArg some (ans m)

private def fixed (word flags : Nat) (_ : Mode) : Output := ⟨word,flags⟩
private def posTiny (m : Mode) : Output := ⟨if m=.rup ∨ m=.rod then 1 else 0,3⟩
private def mixedZero (m : Mode) : Output := ⟨if m=.rdn then 0x8000 else 0,0⟩

theorem opposing_first_positive :
    Replay .e5Half ⟨0x3c,0x3c,0xbc,0x3c,1⟩ (fixed 1 0) := by
  apply positiveReplay _ _ 21 _ (by decide) (by decide)
  intro m; cases m <;> simp only [decodedPack,Nat.log2_two_pow] <;> decide

theorem opposing_first_negative :
    Replay .e5Half ⟨0xbc,0x3c,0x3c,0x3c,1⟩ (fixed 1 0) := by
  apply positiveReplay _ _ 21 _ (by decide) (by decide)
  intro m; cases m <;> simp only [decodedPack,Nat.log2_two_pow] <;> decide

theorem accumulator_largest_tie :
    Replay .e4Half ⟨0x38,0x38,1,1,0xbc00⟩ (fixed 0x0040 0) := by
  apply positiveReplay _ _ 27 _ (by decide) (by decide)
  intro m; cases m <;> simp only [decodedPack,Nat.log2_two_pow] <;> decide

theorem lower_pair_zero :
    Replay .e5Half ⟨1,1,0x81,1,0x3c00⟩ (fixed 0x3c00 0) := by
  apply positiveReplay _ _ 45 _ (by decide) (by decide)
  intro m; cases m <;> simp only [decodedPack,Nat.log2_two_pow] <;> decide

theorem largest_products_cancel :
    Replay .halfSingle ⟨0x7bff,0x7bff,0xfbff,0x7bff,1⟩ (fixed 1 0) := by
  apply positiveReplay _ _ 142 _ (by decide) (by decide)
  intro m; cases m <;> simp only [decodedPack,Nat.log2_two_pow] <;> decide

theorem tiny_product_survives :
    Replay .bfloatSingle ⟨0x7f7f,0x3f80,1,1,0xff7f0000⟩ posTiny := by
  apply positiveReplay _ _ 25 _ (by decide) (by decide)
  intro m; cases m <;> simp only [decodedPack,Nat.log2_two_pow] <;> decide

theorem single_accumulator :
    Replay .e4Bfloat ⟨0,0x38,0x38,0,1⟩ (fixed 1 0) := by
  apply positiveReplay _ _ 10 _ (by decide) (by decide)
  intro m; cases m <;> simp only [decodedPack,Nat.log2_two_pow] <;> decide

theorem unanimous_negative_zero :
    Replay .e4Bfloat ⟨0x80,0x38,0x80,0x38,0x8000⟩ (fixed 0x8000 0) := by
  intro m; rw [raw_words_to_neighbours _ _ _ (by decide)]
  cases m <;> decide

theorem mixed_zero_products :
    Replay .e5Bfloat ⟨0x80,0x3c,0,0x3c,0x8000⟩ mixedZero := by
  intro m; rw [raw_words_to_neighbours _ _ _ (by decide)]
  cases m <;> decide

theorem two_nonzero_cancel :
    Replay .e5Half ⟨0x3c,0x3c,0xbc,0x3c,0⟩ mixedZero := by
  intro m; rw [raw_words_to_neighbours _ _ _ (by decide)]
  cases m <;> decide

#print axioms raw_slices
#print axioms subnormal_fields
#print axioms normal_fields
#print axioms rawFiniteDecode
#print axioms normalized_ticks
#print axioms rawProductSlot
#print axioms rawAccumulatorSlot
#print axioms packer_origins
#print axioms physical_to_packer
#print axioms half32_rebase
#print axioms wire_less_correct
#print axioms left32_bounds
#print axioms wire_network
#print axioms stableSortInputs
#print axioms whole_canonical
#print axioms leading_partial_comparator
#print axioms empty_iff
#print axioms final_shortcut
#print axioms zeroBypassDispatch
#print axioms raw_finite_correct
#print axioms product_is_multiplication
#print axioms raw_words_to_neighbours
#print axioms six_raw_formats
#print axioms opposing_first_positive
#print axioms opposing_first_negative
#print axioms accumulator_largest_tie
#print axioms lower_pair_zero
#print axioms largest_products_cancel
#print axioms tiny_product_survives
#print axioms single_accumulator
#print axioms unanimous_negative_zero
#print axioms mixed_zero_products
#print axioms two_nonzero_cancel
end DotDesign.Raw
