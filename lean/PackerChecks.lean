import Neighbours

namespace DotDesign.Packer
set_option exponentiation.threshold 1024

-- Origins -45, -143 and -291 place the physical subnormal quanta at these shifts.
def fp16 : Format := ⟨10,21,29⟩
def bf16 : Format := ⟨7,10,253⟩
def fp32 : Format := ⟨23,142,253⟩

def Destination (f : Format) : Prop :=
  ∀ (rm : Mode) (w : Window) (z : Int), z≠0 → w.Represents z → HeadBounds w f.p →
    packWindow f rm w = exactPack f rm (decide (z<0)) z.natAbs

theorem destinations_checked : Destination fp16 ∧ Destination bf16 ∧ Destination fp32 := by
  refine ⟨?_,?_,?_⟩ <;> intro rm w z nz hw good
  all_goals exact pack_correct _ _ (by decide) hw good nz

theorem encodings_checked :
    (fp16.hidden,fp16.inf,fp16.signBit) = (0x400,0x7c00,0x8000) ∧
    (bf16.hidden,bf16.inf,bf16.signBit) = (0x80,0x7f80,0x8000) ∧
    (fp32.hidden,fp32.inf,fp32.signBit) = (0x800000,0x7f800000,0x80000000) := by decide +kernel

private def fiveModes (f : Format) (s : Bool) (n cut : Nat) : List Output :=
  [.rne,.rtz,.rdn,.rup,.rmm].map (fun m => packWindow f m (windowAt ⟨s,n⟩ cut))

private def belowNormal (f : Format) (den : Nat) := 2^f.first-2^f.q/den

private theorem head_binade (w : Window) (k : Nat) (lo : 2^k≤w.head)
    (hi : w.head<2^(k+1)) : w.head.log2=k := by
  have nz : w.head≠0 := by have := Nat.two_pow_pos k; omega
  have := (Nat.le_log2 nz).2 lo
  have := (Nat.log2_lt nz).2 hi
  omega

-- E5M2 product -2^-25 and accumulator N. The guard position at N-q/2 is q-2.
theorem fp16_half_quantum :
    fiveModes fp16 false (belowNormal fp16 2) 19 =
      [⟨0x400,3⟩,⟨0x3ff,3⟩,⟨0x3ff,3⟩,⟨0x400,3⟩,⟨0x400,3⟩] := by
  have h0 := head_binade (windowAt ⟨false,belowNormal fp16 2⟩ 19) 11 (by decide) (by decide)
  simp only [fiveModes,List.map_cons,List.map_nil,packWindow,h0]
  decide

-- BF16 products -2^-150 and -2^-151 with the same FP32 accumulator N.
theorem fp32_tininess_witnesses :
    fiveModes fp32 false (belowNormal fp32 2) 140 =
      [⟨0x800000,3⟩,⟨0x7fffff,3⟩,⟨0x7fffff,3⟩,⟨0x800000,3⟩,⟨0x800000,3⟩] ∧
    fiveModes fp32 false (belowNormal fp32 4) 140 =
      [⟨0x800000,1⟩,⟨0x7fffff,3⟩,⟨0x7fffff,3⟩,⟨0x800000,1⟩,⟨0x800000,1⟩] := by
  have h0 := head_binade (windowAt ⟨false,belowNormal fp32 2⟩ 140) 24 (by decide) (by decide)
  have h1 := head_binade (windowAt ⟨false,belowNormal fp32 4⟩ 140) 24 (by decide) (by decide)
  simp only [fiveModes,List.map_cons,List.map_nil,packWindow,h0,h1]
  decide

-- Open tails on either side of the RNE threshold at minimum normal.
theorem sticky_threshold_witnesses :
    packWindow fp32 .rne (windowAt ⟨false,belowNormal fp32 4-1⟩ 140) = ⟨0x800000,3⟩ ∧
    packWindow fp32 .rne (windowAt ⟨false,belowNormal fp32 4+1⟩ 140) = ⟨0x800000,1⟩ := by
  have h0 := head_binade (windowAt ⟨false,belowNormal fp32 4-1⟩ 140) 24 (by decide) (by decide)
  have h1 := head_binade (windowAt ⟨false,belowNormal fp32 4+1⟩ 140) 24 (by decide) (by decide)
  simp only [fiveModes,List.map_cons,List.map_nil,packWindow,h0,h1]
  decide

theorem overflow_witnesses :
    let max := magnitudeTicks bf16 (bf16.inf-1)
    let halfUlp := 2^(bf16.q+bf16.span-1)
    fiveModes bf16 false (max+halfUlp) (bf16.q+bf16.span-1) =
      [⟨0x7f80,5⟩,⟨0x7f7f,1⟩,⟨0x7f7f,1⟩,⟨0x7f80,5⟩,⟨0x7f80,5⟩] ∧
    fiveModes bf16 true (2^bf16.limit) bf16.limit =
      [⟨0xff80,5⟩,⟨0xff7f,5⟩,⟨0xff80,5⟩,⟨0xff7f,5⟩,⟨0xff80,5⟩] := by
  dsimp only
  have h0 := head_binade (windowAt ⟨false,magnitudeTicks bf16 (bf16.inf-1)+2^(bf16.q+bf16.span-1)⟩ (bf16.q+bf16.span-1)) 8 (by decide) (by decide)
  have h1 := head_binade (windowAt ⟨true,2^bf16.limit⟩ bf16.limit) 0 (by decide) (by decide)
  simp only [fiveModes,List.map_cons,List.map_nil,packWindow,h0,h1]
  decide

theorem signed_zero_witnesses :
    fiveModes fp32 true 1 0 =
      [⟨0x80000000,3⟩,⟨0x80000000,3⟩,⟨0x80000001,3⟩,⟨0x80000000,3⟩,⟨0x80000000,3⟩] ∧
    finiteWindow fp16 .rne ⟨true,0⟩ ⟨true,0⟩ ⟨true,0⟩ ⟨true,0,0,false⟩=⟨0x8000,0⟩ ∧
    finiteWindow fp16 .rdn ⟨false,1⟩ ⟨true,1⟩ ⟨false,0⟩ ⟨false,0,0,false⟩=⟨0x8000,0⟩ ∧
    finiteWindow fp16 .rne ⟨false,1⟩ ⟨true,1⟩ ⟨false,0⟩ ⟨false,0,0,false⟩=⟨0,0⟩ := by
  have h0 := head_binade (windowAt ⟨true,1⟩ 0) 0 (by decide) (by decide)
  simp only [fiveModes,List.map_cons,List.map_nil,packWindow,h0]
  decide

#print axioms sign_reflection
#print axioms guard_distance
#print axioms guard_grid
#print axioms quantize_correct
#print axioms window_top
#print axioms last_interval
#print axioms binade_threshold
#print axioms full_correct
#print axioms full_threshold
#print axioms pack_correct
#print axioms finite_window_correct
#print axioms three_packed_correct
#print axioms ordered_codes
#print axioms adjacent_codes
#print axioms encoded_neighbour_choice
#print axioms exact_decoded
#print axioms three_decoded_correct
#print axioms virtual_endpoints
#print axioms pack_flag_fields
#print axioms neighbour_inexact
#print axioms first_interval
#print axioms destination_thresholds
#print axioms unlimited_index_bounds
#print axioms finite_code_bound
#print axioms destinations_checked
#print axioms encodings_checked
#print axioms fp16_half_quantum
#print axioms fp32_tininess_witnesses
#print axioms sticky_threshold_witnesses
#print axioms overflow_witnesses
#print axioms signed_zero_witnesses
end DotDesign.Packer
