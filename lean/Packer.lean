import Alignment

namespace DotDesign.Packer

/-- Rounding direction on a magnitude after reflecting negative operands. -/
inductive Rule | inward | outward | even | away | odd deriving Repr, DecidableEq

def rule : Mode → Bool → Rule
  | .rne, _ => .even
  | .rmm, _ => .away
  | .rod, _ => .odd
  | .rtz, _ => .inward
  | .rdn, neg => if neg then .outward else .inward
  | .rup, neg => if neg then .inward else .outward

def reflected : Mode → Mode
  | .rdn => .rup
  | .rup => .rdn
  | m => m

theorem sign_reflection (m : Mode) (s : Bool) : rule (reflected m) (!s) = rule m s := by
  cases m <;> cases s <;> rfl

structure Quant where
  index : Nat
  nx : Bool
  deriving DecidableEq, Repr

/-- On the grid of stride 2*d, lo and lo+1 bracket the input.
r is its distance from lo, and 2*d-r is its distance from lo+1. -/
def preferUpper (m : Rule) (lo r step : Nat) : Bool :=
  match m with
  | .inward => false
  | .odd => decide (r ≠ 0 ∧ lo%2 = 0)
  | .outward => decide (r ≠ 0)
  | .even => decide (step-r < r ∨ (step-r = r ∧ lo%2 = 1))
  | .away => decide (step-r ≤ r)

def neighbour (m : Rule) (n d : Nat) : Quant :=
  let step := d*2
  let lo := n/step
  let r := n%step
  ⟨lo+(preferUpper m lo r step).toNat, decide (r≠0)⟩

def roundBits (m : Rule) (w : Window) : Quant :=
  let lo := w.head/2
  let guard := decide (w.head%2=1)
  let nx := guard || w.sticky
  let inc := match m with
    | .inward => false
    | .odd => nx && decide (lo%2=0)
    | .outward => nx
    | .even => guard && (w.sticky || decide (lo%2=1))
    | .away => guard
  ⟨lo+inc.toNat,nx⟩

theorem guard_distance (m : Rule) (x : Term) (g : Nat) :
    roundBits m (windowAt x g) = neighbour m x.mag (2^g) := by
  have d := Nat.two_pow_pos g
  have tail := Nat.mod_lt x.mag d
  have bit := Nat.mod_lt (x.mag / 2^g) (by decide : 0 < 2)
  simp only [roundBits, neighbour, windowAt, ← Nat.div_div_eq_div_mul,
    Nat.mod_mul (a := 2^g) (b := 2)]
  by_cases b : x.mag/2^g%2=1
  · let r := x.mag%2^g
    have near : 2^g*2-(r+2^g) < r+2^g ↔ r≠0 := by dsimp [r]; omega
    have tie : 2^g*2-(r+2^g) = r+2^g ↔ r=0 := by dsimp [r]; omega
    have away : 2^g*2-(r+2^g) ≤ r+2^g := by omega
    have nx : r+2^g≠0 := by omega
    dsimp [r] at near tie away nx
    cases m <;> simp only [b,Nat.mul_one,preferUpper,near,tie,away,nx,
      decide_true,Bool.true_or,Bool.true_and]
    all_goals by_cases zero : x.mag%2^g=0 <;> simp [zero,Nat.ne_of_gt d]
  · have z : x.mag/2^g%2=0 := by omega
    cases m <;> simp [preferUpper,z] <;> omega

/-- Only an exact head can be refined to a finer guard. -/
def atGuard (w : Window) (g : Nat) : Window :=
  if w.shift ≤ g then w.coarsen (g-w.shift)
  else ⟨w.neg,w.head*2^(w.shift-g),g,false⟩

theorem guard_grid {w : Window} {z : Int} (hw : w.Represents z) (g : Nat)
    (accessible : w.sticky=true → w.shift ≤ g) :
    atGuard w g = windowAt ⟨w.neg,z.natAbs⟩ g := by
  unfold atGuard
  split
  · rename_i h
    exact (congrArg (fun v : Window => v.coarsen (g-w.shift)) hw.1).trans
      (by rw [coarsen_correct, Nat.add_sub_of_le h])
  · rename_i h
    have ex : w.sticky=false := by cases hs : w.sticky <;> simp_all
    have recov := congrArg Term.mag (restore_exact hw.1 ex)
    change 2^w.shift * w.head = z.natAbs at recov
    have power : 2^w.shift = 2^(w.shift-g)*2^g := by rw [← Nat.pow_add]; congr 1; omega
    rw [power, Nat.mul_comm _ w.head, ← Nat.mul_assoc] at recov
    simp [windowAt,← recov, Nat.mul_div_cancel _ (Nat.two_pow_pos g)]

def quantize (m : Rule) (w : Window) (g : Nat) := roundBits m (atGuard w g)

theorem quantize_correct {w : Window} {z : Int} (hw : w.Represents z) (m : Rule) (g : Nat)
    (accessible : w.sticky=true → w.shift ≤ g) :
    quantize m w g = neighbour m z.natAbs (2^g) := by
  rw [quantize, guard_grid hw g accessible, guard_distance]

theorem window_top {w : Window} {z : Int} (hw : w.Represents z) (nz : w.head ≠ 0) :
    w.shift+w.head.log2 = z.natAbs.log2 := by
  have q := congrArg Window.head hw.1
  change w.head = z.natAbs/2^w.shift at q
  have lower := Nat.log2_self_le nz
  have upper := (Nat.log2_lt nz).1 (Nat.lt_succ_self w.head.log2)
  rw [q] at lower upper
  have lo := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).1 lower
  have hi := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).1 upper
  rw [← Nat.pow_add] at lo hi
  have n : z.natAbs≠0 := by have := Nat.two_pow_pos ((z.natAbs/2^w.shift).log2+w.shift); omega
  have lt := (Nat.log2_lt n).2 hi
  have le := (Nat.le_log2 n).2 lo
  rw [q]; omega

/-- First integer tick that reaches an even boundary B. Its immediate
predecessor on the unbounded-p grid is B-2*d. -/
def threshold (m : Rule) (B d : Nat) : Nat :=
  match m with
  | .inward | .odd => B
  | .outward => B-2*d+1
  | .even | .away => B-d

theorem neighbour_bounds (m : Rule) (n d : Nat) :
    n/(d*2) ≤ (neighbour m n d).index ∧ (neighbour m n d).index ≤ n/(d*2)+1 := by
  change _ ≤ n/(d*2) + (preferUpper m _ _ _).toNat ∧ _ ≤ _
  cases h : preferUpper m (n/(d*2)) (n%(d*2)) (d*2) <;> simp [neighbour,h]

/-- Saturation of the last interval below a binade boundary. At its midpoint
both nearest rules choose the even upper index. -/
theorem last_interval (m : Rule) (n k d : Nat) (pos : 0<d) (odd : k%2=1)
    (below : n < (k+1)*(d*2)) :
    (neighbour m n d).index = k+1 ↔ threshold m ((k+1)*(d*2)) d ≤ n := by
  have stride : 0<d*2 := by omega
  have eqB : (k+1)*(d*2) = k*(d*2)+d*2 := by rw [Nat.add_mul]; simp
  by_cases low : n < k*(d*2)
  · have lt := (Nat.div_lt_iff_lt_mul stride).2 low
    have := (neighbour_bounds m n d).2
    cases m <;> simp only [threshold,eqB] <;> omega
  · have ge := (Nat.le_div_iff_mul_le stride).2 (Nat.le_of_not_gt low)
    have lt := (Nat.div_lt_iff_lt_mul stride).2 below
    have idx : n/(d*2)=k := by omega
    have decomp := Nat.div_add_mod n (d*2)
    rw [idx, Nat.mul_comm (d*2) k] at decomp
    have bound := Nat.mod_lt n stride
    let r := n%(d*2)
    have middle : (d*2-r < r ∨ d*2-r=r ∧ k%2=1) ↔ d ≤ r := by omega
    have half : d*2-r ≤ r ↔ d ≤ r := by omega
    dsimp [r] at middle half
    cases m <;> simp only [neighbour,preferUpper,idx,threshold,eqB,middle,half]
    all_goals by_cases nx : n%(d*2)=0 <;> by_cases up : d ≤ n%(d*2) <;>
      simp [nx,up,odd] <;> omega

/-- Exponent after unlimited-exponent rounding, measured above the common
tick origin. The unrounded leading position is t. -/
def roundedTop (t p index : Nat) := t + (if index=2^p then 1 else 0)

theorem binade_threshold (m : Rule) (n p b : Nat) (pos : n≠0) (precision : 0<p)
    (edge : p+1 ≤ b) :
    let g := n.log2-p
    let q := neighbour m n (2^g)
    b ≤ roundedTop n.log2 p q.index ↔ threshold m (2^b) (2^(b-p-1)) ≤ n := by
  dsimp only
  let t := n.log2
  let d := 2^(b-p-1)
  have dpos : 0<d := Nat.two_pow_pos _
  have tlo := Nat.log2_self_le pos
  have thi := (Nat.log2_lt pos).1 (Nat.lt_succ_self n.log2)
  have bound : 2^b = 2^p*(d*2) := by
    dsimp [d]; rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
  have small : d*2 ≤ 2^(b-1) := by
    dsimp [d]; rw [← Nat.pow_succ]; apply Nat.pow_le_pow_right (by decide); omega
  have half : 2^b = 2^(b-1)*2 := by rw [← Nat.pow_succ]; congr 1; omega
  change (b ≤ roundedTop t p (neighbour m n (2^(t-p))).index ↔ threshold m (2^b) d ≤ n)
  by_cases past : b ≤ t
  · have big := (Nat.le_log2 pos).1 past
    have reach : threshold m (2^b) d ≤ n := by cases m <;> simp only [threshold] <;> omega
    exact iff_of_true (by unfold roundedTop; omega) reach
  by_cases near : t+1=b
  · have lo : (2^p-1)+1=2^p := by have := Nat.two_pow_pos p; omega
    have even : 2^p = 2^(p-1)*2 := by rw [← Nat.pow_succ]; congr 1; omega
    have odd : (2^p-1)%2=1 := by have := Nat.two_pow_pos (p-1); omega
    have step : 2^(t-p)=d := by dsimp [d]; congr 1; omega
    have less : n < ((2^p-1)+1)*(d*2) := by rw [lo,←bound,←near]; exact thi
    have iff := last_interval m n (2^p-1) d dpos odd less
    rw [lo,←bound] at iff
    rw [step,←iff]; unfold roundedTop; split <;> omega
  · have below : n < 2^(b-1) := (Nat.log2_lt pos).1 (by change t<b-1; omega)
    have unreachable : ¬ threshold m (2^b) d ≤ n := by cases m <;> simp only [threshold] <;> omega
    exact iff_of_false (by unfold roundedTop; split <;> omega) unreachable

end DotDesign.Packer
