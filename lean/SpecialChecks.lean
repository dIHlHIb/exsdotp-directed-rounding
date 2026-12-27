import SpecialDispatch

namespace DotDesign.Raw.Special
open Packer

def PairCorrect (k : PairId) := ∀ r rm, Valid k r → evaluate k rm r=architecture k rm r

theorem six_all_formats : PairCorrect .e4Half ∧ PairCorrect .e5Half ∧ PairCorrect .e4Bfloat ∧
    PairCorrect .e5Bfloat ∧ PairCorrect .halfSingle ∧ PairCorrect .bfloatSingle := by
  repeat' constructor
  all_goals intro r m h; exact all_words_to_architecture _ m r h

theorem fpnew_e4m3 :
    let f := PairId.e4Half.source
    decode f 0x00=⟨.zero,false⟩ ∧ decode f 0x80=⟨.zero,true⟩ ∧
    decode f 0x77=⟨.number,false⟩ ∧ decode f 0x78=⟨.inf,false⟩ ∧
    decode f 0xf8=⟨.inf,true⟩ ∧ decode f 0x79=⟨.signaling,false⟩ ∧
    decode f 0x7d=⟨.quiet,false⟩ ∧ payload f 0x79=1 ∧ payload f 0x7d=1 := by decide

structure Witness where
  pair : PairId
  words : Words
  word : Nat
  flags : Nat
  deriving DecidableEq

def witnesses : List Witness := [
  ⟨.halfSingle,⟨0xfc01,0x3c00,0x3c00,0x3c00,0⟩,0x7fc00000,16⟩,
  ⟨.halfSingle,⟨0xfe01,0x3c00,0x3c00,0x3c00,0⟩,0x7fc00000,0⟩,
  ⟨.bfloatSingle,⟨0x3f80,0x3f80,0x3f80,0x3f80,0xff800001⟩,0x7fc00000,16⟩,
  ⟨.bfloatSingle,⟨0x3f80,0x3f80,0x3f80,0x3f80,0xffc00001⟩,0x7fc00000,0⟩,
  ⟨.halfSingle,⟨0x8000,0xfc00,0x3c00,0x3c00,0x7fc00001⟩,0x7fc00000,16⟩,
  ⟨.bfloatSingle,⟨0x7fc1,0x3f80,0xff80,0,0x80000000⟩,0x7fc00000,16⟩,
  ⟨.halfSingle,⟨0x7c00,0x3c00,0xfc00,0x3c00,0x7fc00001⟩,0x7fc00000,0⟩,
  ⟨.bfloatSingle,⟨0x7f80,0x3f80,0xff80,0x3f80,0⟩,0x7fc00000,16⟩,
  ⟨.halfSingle,⟨0x7c00,0xbc00,0x3c00,0x3c00,0xff800000⟩,0xff800000,0⟩,
  ⟨.bfloatSingle,⟨0xff80,0xbf80,0x3f80,0x3f80,0⟩,0x7f800000,0⟩,
  ⟨.e4Half,⟨0x79,0x38,0,0,0⟩,0x7e00,16⟩,
  ⟨.e4Half,⟨0x7d,0x38,0,0,0⟩,0x7e00,0⟩]

private def pinned (w : Witness) : Bool :=
  let route := laneRoute w.pair w.words
  decide (route≠.finite) && decide (renderLane w.pair.pack route ⟨0,0⟩=⟨w.word,w.flags⟩)

private theorem pinned_all : witnesses.all pinned = true := by decide

theorem directed_all_modes (w : Witness) (member : w∈witnesses) (rm : Mode) :
    evaluate w.pair rm w.words=⟨w.word,w.flags⟩ := by
  have h := List.all_eq_true.mp pinned_all w member
  simp only [pinned,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨special,out⟩ := h
  unfold evaluate
  cases eqn : laneRoute w.pair w.words with
  | finite => exact (special eqn).elim
  | nan _ => simpa only [eqn,renderLane] using out
  | infinity _ => simpa only [eqn,renderLane] using out

#print axioms quiet_payload
#print axioms decode_agrees
#print axioms finite_branch
#print axioms class_iff_region
#print axioms unique_region
#print axioms sign_and_payload
#print axioms finite_zero_coefficient
#print axioms special_fields
#print axioms paired_nan_payloads
#print axioms signed_zeros
#print axioms product_class
#print axioms scan_priority
#print axioms product_scan_correct
#print axioms invalid_precedes
#print axioms quiet_precedes_conflict
#print axioms infinities_after_nans
#print axioms scan_finite
#print axioms route_correct
#print axioms finite_domain
#print axioms exceptional_encoding
#print axioms canonical_nan_fields
#print axioms infinity_fields
#print axioms all_words_to_architecture
#print axioms six_all_formats
#print axioms fpnew_e4m3
#print axioms directed_all_modes

end DotDesign.Raw.Special
