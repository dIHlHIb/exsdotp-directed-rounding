import Std

/- SPDX-License-Identifier: SHL-0.51
   Modified upstream material: a translation to Lean, made in December 2026,
   of parts of fpnew_sdotp_multi.sv and fpnew_rounding.sv from PULP CVFPU,
   copyright ETH Zurich and University of Bologna, under the Solderpad
   Hardware License 0.51 (see LICENSE and SOURCES.md).
   dIHlHIb. AI-made, no human review.
   Scalar E5M2 → BF16, zero pipeline registers, one enabled pair, boxed,
   SDOTP, op_mod = 0. This is a manual slice of the original circuitry
   at 35cb37e0c604b46bf6b62c0c91b05a60ed7c9cd3. Guards reject all paths
   outside the slice. No use of the replacement alignment or packer. -/
namespace Original
set_option maxRecDepth 4096

inductive Mode where
  | RTZ | RDN | RUP | ROD
  deriving DecidableEq, Repr
open Mode
abbrev Output := Nat × Nat   -- word, five exception bits
structure Input where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat

def sample (e : Nat) : Input := ⟨0xf0,0x5f,0x68,0x7a,e⟩

-- Signed values in units of 2^-16 for normal E5M2 and 2^-133 for BF16.
def ex (x : Nat) := x / 4 % 32
def sig (x : Nat) := 4 + x%4
def small (x : Nat) : Int :=
  let mag : Int := sig x * 2^(ex x - 1)
  if x < 128 then mag else -mag
def bf (x : Nat) : Int :=
  let a := x/128%256
  let mag : Int := if a = 0 then x%128 else (128+x%128)*2^(a-1)
  if x < 32768 then mag else -mag
def correction (x : Input) := small x.a * small x.b + small x.c * small x.d
def exactSum (x : Input) := bf x.e + correction x * 2^101

/-- For a strictly positive sum between consecutive positive normal BF16
words, the endpoints give all four exact rounding decisions. -/
def spec (x : Input) (mode : Mode) (lo : Nat) (answer : Output) : Prop :=
  128 ≤ lo ∧ lo+1 < 0x7f80 ∧ bf lo < exactSum x ∧ exactSum x < bf (lo+1) ∧
  answer = (match mode with
    | RTZ | RDN => lo
    | RUP => lo+1
    | ROD => if lo%2 = 1 then lo else lo+1, 1)

/-- State the counterexamples independently of the implementation below.
A failed branch guard returns none, which cannot witness a result. -/
def Claim (unit : Input → Mode → Option Output) :=
  let x := sample 0x613f
  let y := sample 0x613e
  0 < bf x.e ∧ correction x = 96993280 * 2^32 ∧ 0 < correction x ∧
  bf 0x613e < bf x.e ∧
  spec x RTZ x.e (0x613f,1) ∧ unit x RTZ = some (0x613e,1) ∧
  spec x RDN x.e (0x613f,1) ∧ unit x RDN = some (0x613e,1) ∧
  spec x RUP x.e (0x6140,1) ∧ unit x RUP = some (0x613f,1) ∧
  spec y ROD y.e (0x613f,1) ∧ unit y ROD = some (0x613d,1)

-- fpnew_sdotp_multi.sv. For these normal inputs the signed exponent
-- intermediates fit 10 bits. The two products have six significand bits.
def normal (x : Nat) := x < 256 && 0 < ex x && ex x < 31
def prodExp (u v : Nat) := ex u + ex v + 127 + 1 - 2*15
def prodSig (u v : Nat) := (sig u * sig v) <<< 2
def prodSign (u v : Nat) := u.testBit 7 ^^ v.testBit 7

structure Trace where
  gap1 : Nat
  gap2 : Nat
  lost1 : Nat
  lost2 : Nat
  sum1 : Nat
  sum2 : Nat
  pre : Nat
  guardBit : Bool
  sticky : Bool
  deriving DecidableEq, Repr

def datapath (x : Input) : Option Trace := do
  guard ([x.a,x.b,x.c,x.d].all normal && 128 ≤ x.e && x.e < 0x7f80)
  let exX := prodExp x.a x.b
  let exY := prodExp x.c x.d
  let exZ := x.e / 128
  -- exponent_cmp = 000, z (positive), y (positive), x (negative).
  guard (exX < exY && exY < exZ && prodSign x.a x.b && !prodSign x.c x.d)
  let maxSig := 128 + x.e%128
  -- First shift: 27-bit concatenation, 19 retained and 8 sticky.
  let gap1 := exZ-exY
  let aligned1 := (prodSig x.c x.d <<< 19) >>> min gap1 19
  let lost1 := aligned1 % 256
  let sum1 := (maxSig <<< 11) + aligned1 / 256
  -- Addition cannot take the exact-cancellation bypass. Carry is
  -- preserved in mantissa_w. Second shift has 23 retained bits.
  let expW := exZ+1
  let gap2 := expW-exX
  let aligned2 := (prodSig x.a x.b <<< 23) >>> min gap2 23
  let lost2 := aligned2 % 256
  let complemented := (2^23-1) ^^^ (aligned2 / 256)
  let raw := (sum1 <<< 3) + complemented + (if lost2 = 0 then 1 else 0)
  guard (raw.testBit 23) -- no sign reversal in the subtraction
  let sum2 := raw % 2^23
  -- 24-bit leading-zero count, positive normal branch and small_norm.
  guard (2^21 ≤ sum2 && sum2 < 2^22)
  let lzc := 2  -- exactly two leading zeros in the 24-bit LZC input
  guard (0 < lzc && lzc < expW+1)
  let shifted := sum2 <<< (lzc-1)
  let normExp := expW+1-lzc
  guard (!shifted.testBit 23 && shifted.testBit 22 && normExp > 0)
  let finalExp := normExp
  guard (finalExp < 254)
  let finalSig := shifted >>> 14
  let tailBits := shifted % 2^14
  -- First add, second subtract, no zero operand, bypass disabled.
  let clear := lost1 != 0 && lost2 == 0 && tailBits == 0
  let sticky := !clear && (tailBits != 0 || lost1 != 0 || lost2 != 0)
  let pre := finalExp*128 + (finalSig >>> 1)%128
  return ⟨gap1,gap2,lost1,lost2,sum1,sum2,pre,finalSig.testBit 0,sticky⟩

-- fpnew_rounding.sv, positive sign. Only NX can be set.
def original (x : Input) (mode : Mode) : Option Output := do
  let t ← datapath x
  let nx := t.guardBit || t.sticky
  let up := match mode with
    | RTZ | RDN => false
    | RUP => nx
    | ROD => !t.pre.testBit 0 && nx
  return (t.pre + up.toNat, nx.toNat)

theorem trace :
    datapath (sample 0x613f) =
      some ⟨40,46,0x60,0x70,0x5f800,0x2fbfff,0x613e,true,true⟩ := by decide +kernel

theorem counterexamples : Claim original := by
  unfold Claim spec
  decide +kernel

#print axioms counterexamples
end Original

