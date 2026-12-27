import Packer

namespace DotDesign.Packer

/-- q is the subnormal quantum exponent in integer ticks; span is emax-emin. -/
structure Format where
  fb : Nat
  q : Nat
  span : Nat
  deriving DecidableEq, Repr

def Format.p (f : Format) := f.fb+1
def Format.hidden (f : Format) := 2^f.fb
def Format.first (f : Format) := f.q+f.fb
def Format.limit (f : Format) := f.first+f.span+1
def Format.inf (f : Format) := (f.span+2)*f.hidden
def Format.signBit (f : Format) := (f.span+3)*f.hidden
def signedWord (f : Format) (s : Bool) (magnitude : Nat) := (if s then f.signBit else 0)+magnitude

structure Output where
  word : Nat
  flags : Nat
  deriving DecidableEq, Repr

def saturation (m : Rule) (f : Format) :=
  if m = .inward ∨ m = .odd then f.inf-1 else f.inf

/-- Flags in architectural order NV,DZ,OF,UF,NX for the finite path. -/
def flags (nx tiny : Bool) : Nat := if nx then (if tiny then 3 else 1) else 0

/-- Exact short heads can have their precision-p guard below the common tick.
Left-justify the exact integer to the unbounded binade's precision in that case. -/
def fullQuant (m : Rule) (w : Window) (t p : Nat) : Quant :=
  if t<p then ⟨w.head*2^w.shift*2^(p-1-t),false⟩ else quantize m w (t-p)

def exactFull (m : Rule) (n p : Nat) : Quant :=
  if n.log2<p then ⟨n*2^(p-1-n.log2),false⟩ else neighbour m n (2^(n.log2-p))

theorem full_correct {w : Window} {z : Int} {p : Nat} (hw : w.Represents z)
    (good : HeadBounds w p) (m : Rule) :
    fullQuant m w z.natAbs.log2 p = exactFull m z.natAbs p := by
  unfold fullQuant exactFull
  split
  · rename_i lt
    have ex : w.sticky=false := by
      cases hs : w.sticky
      · rfl
      · have := guard_available hw good hs; omega
    have eqn := congrArg Term.mag (restore_exact hw.1 ex)
    change 2^w.shift*w.head = z.natAbs at eqn
    rw [Nat.mul_comm w.head,eqn]
  · apply quantize_correct hw
    intro tail; have := guard_available hw good tail; omega

theorem full_threshold (m : Rule) (n p b : Nat) (pos : n≠0) (precision : 0<p) (edge : p+1≤b) :
    b ≤ roundedTop n.log2 p (exactFull m n p).index ↔ threshold m (2^b) (2^(b-p-1)) ≤ n := by
  by_cases h : n.log2<p
  · have both : ∀ i, ¬ b ≤ roundedTop n.log2 p i := by intro i; unfold roundedTop; split <;> omega
    have base := binade_threshold m n p b pos precision edge
    exact iff_of_false (both _) (fun reached => both _ (base.mpr reached))
  · simpa [exactFull,h] using binade_threshold m n p b pos precision edge

/-- Mirrors the carry renormalization and normal/subnormal branches of pack(). -/
def packWindow (f : Format) (rm : Mode) (w : Window) : Output :=
  let m := rule rm w.neg
  let t := w.shift+w.head.log2
  let full := fullQuant m w t f.p
  let carry := full.index=2^f.p
  let rt := roundedTop t f.p full.index
  if f.limit ≤ rt then ⟨signedWord f w.neg (saturation m f),5⟩
  else if t<f.first then
    let sub := quantize m w (f.q-1)
    ⟨signedWord f w.neg sub.index,flags sub.nx (decide (rt<f.first))⟩
  else
    let significand := if carry then full.index/2 else full.index
    let code := (rt-f.first+1)*f.hidden + (significand-f.hidden)
    ⟨signedWord f w.neg code, flags full.nx false⟩

/-- The encoded lower neighbour of a positive normal has code
(t-first)*hidden + floor(n/stride). In the subnormal bin the offset is zero.
The virtual successor of max-finite has magnitude 2^limit ticks. -/
def exactPack (f : Format) (rm : Mode) (s : Bool) (n : Nat) : Output :=
  let m := rule rm s
  if threshold m (2^f.limit) (2^(f.limit-f.p-1)) ≤ n then
    ⟨signedWord f s (saturation m f),5⟩
  else
    let g := max (n.log2-f.p) (f.q-1)
    let stored := neighbour m n (2^g)
    let code := (n.log2-f.first)*f.hidden + stored.index
    let tiny := n < threshold m (2^f.first) (2^(f.first-f.p-1))
    ⟨signedWord f s code, flags stored.nx (decide tiny)⟩

/-- The pre-renormalization index on the unlimited grid. An upper-end carry
is exactly 2^p; dividing it by two restores the hidden bit. -/
theorem unlimited_index_bounds (f : Format) (m : Rule) {n : Nat} (nz : n≠0) :
    f.hidden ≤ (exactFull m n f.p).index ∧ (exactFull m n f.p).index ≤ 2^f.p := by
  let t := n.log2
  have lo := Nat.log2_self_le nz
  have hi := (Nat.log2_lt nz).1 (Nat.lt_succ_self n.log2)
  by_cases short : t<f.p
  · have e : t+(f.p-1-t)=f.fb := by unfold Format.p at *; omega
    have low := Nat.mul_le_mul_right (2^(f.p-1-t)) lo
    have high := Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos (f.p-1-t))
    change 2^t*2^(f.p-1-t) ≤ _ at low
    change n*2^(f.p-1-t) < 2^(t+1)*2^(f.p-1-t) at high
    rw [←Nat.pow_add,e] at low
    rw [←Nat.pow_add,show t+1+(f.p-1-t)=f.p by unfold Format.p at *; omega] at high
    change n.log2 < f.p at short
    simp only [exactFull,short,if_true]
    exact ⟨low,Nat.le_of_lt high⟩
  · let d := 2^(t-f.p)
    have cap : 2^f.p*(d*2)=2^(t+1) := by
      unfold d; rw [←Nat.pow_succ,←Nat.pow_add]; congr 1; omega
    have bot : f.hidden*(d*2)=2^t := by
      unfold d Format.hidden; rw [←Nat.pow_succ,←Nat.pow_add]; congr 1
      unfold Format.p at *; omega
    have pos := Nat.mul_pos (Nat.two_pow_pos (t-f.p)) (by decide : 0<2)
    have a := (Nat.le_div_iff_mul_le pos).2 (bot ▸ lo)
    have b : n/(d*2)<2^f.p := (Nat.div_lt_iff_lt_mul pos).2 (cap ▸ hi)
    have ⟨l,u⟩ := neighbour_bounds m n d
    change f.hidden≤(exactFull m n f.p).index ∧ (exactFull m n f.p).index≤2^f.p
    have eqn : exactFull m n f.p=neighbour m n d := by simp [exactFull,short,d,t]
    rw [eqn]
    exact ⟨Nat.le_trans a l,by omega⟩

theorem pack_correct {w : Window} {z : Int} (f : Format) (rm : Mode)
    (fine : 2 ≤ f.q) (hw : w.Represents z) (good : HeadBounds w f.p) (nz : z≠0) :
    packWindow f rm w = exactPack f rm (decide (z<0)) z.natAbs := by
  have hn := fun h => nz (Int.natAbs_eq_zero.mp h)
  have head : w.head≠0 := fun h => nz ((zero_head_iff hw good).mp h)
  have sign : w.neg=decide (z<0) := by
    have h := hw.2
    cases hs : w.neg <;> simp [hs,Term.value] at h ⊢ <;> omega
  let n := z.natAbs
  let m := rule rm w.neg
  have fmin : f.p+1 ≤ f.first := by unfold Format.first Format.p; omega
  have limit : f.p+1 ≤ f.limit := by unfold Format.limit; omega
  have ofl := full_threshold m n f.p f.limit hn (Nat.succ_pos _) limit
  have ufl := full_threshold m n f.p f.first hn (Nat.succ_pos _) fmin
  rw [← sign]; unfold packWindow exactPack
  simp only [window_top hw head,full_correct hw good]
  have nm : z.natAbs=n := rfl
  have md : rule rm w.neg=m := rfl
  simp only [nm,md,←ofl]
  split
  · rfl
  · by_cases sub : n.log2<f.first
    · have g : n.log2-f.p ≤ f.q-1 := by unfold Format.first Format.p at *; omega
      have acc : w.sticky=true → w.shift ≤ f.q-1 := by
        intro hs; have h := guard_available hw good hs; change w.shift+f.p ≤ n.log2 at h; omega
      have tin : (roundedTop n.log2 f.p (exactFull m n f.p).index < f.first) =
          (n < threshold m (2^f.first) (2^(f.first-f.p-1))) := propext (by omega)
      simp [sub,Nat.max_eq_right g,Nat.sub_eq_zero_of_le (Nat.le_of_lt sub),
        quantize_correct hw m _ acc,tin,n]
    · have pad : f.p ≤ n.log2 := by omega
      have g : f.q-1 ≤ n.log2-f.p := by unfold Format.first Format.p at *; omega
      have rt : f.first ≤ roundedTop n.log2 f.p (exactFull m n f.p).index := by
        unfold roundedTop; omega
      have notTiny : ¬n < threshold m (2^f.first) (2^(f.first-f.p-1)) := by omega
      have normal : exactFull m n f.p = neighbour m n (2^(n.log2-f.p)) := by simp [exactFull, Nat.not_lt.mpr pad]
      have h : f.hidden ≤ (neighbour m n (2^(n.log2-f.p))).index := by
        rw [←normal]; exact (unlimited_index_bounds f m hn).1
      have step : n.log2+1-f.first = n.log2-f.first+1 := by omega
      have double : 2^f.p=f.hidden*2 := Nat.pow_succ ..
      simp only [if_neg sub,Nat.max_eq_left g,normal,notTiny,decide_false]
      congr 2
      by_cases carry : (neighbour m n (2^(n.log2-f.p))).index = 2^f.p
      · simp [roundedTop,carry,double,step,Nat.add_mul]; omega
      · simp [roundedTop,carry,Nat.add_mul]; omega

/-- Handles the exact-zero sign before any call to the positive-magnitude packer. -/
def finiteWindow (f : Format) (rm : Mode) (a b c : Term) (w : Window) : Output :=
  if w.head=0 then ⟨signedWord f (zeroSign a b c rm) 0,0⟩ else packWindow f rm w

def finiteSpec (f : Format) (rm : Mode) (a b c : Term) : Output :=
  let z := exactTotal a b c
  if z=0 then ⟨signedWord f (zeroSign a b c rm) 0,0⟩ else exactPack f rm (decide (z<0)) z.natAbs

theorem finite_window_correct (f : Format) (rm : Mode) (a b c : Term) (w : Window)
    (fine : 2≤f.q) (hw : w.Represents (exactTotal a b c)) (good : HeadBounds w f.p) :
    finiteWindow f rm a b c w = finiteSpec f rm a b c := by
  unfold finiteWindow finiteSpec
  simp only [zero_head_iff hw good]; split
  · rfl
  · apply pack_correct f rm fine hw good; assumption

theorem three_packed_correct {h m l H M L} (f : Format) (rm : Mode) (fine : 2≤f.q)
    (i : Inputs h m l H M L f.p) :
    finiteWindow f rm h m l (threeWindow h m l H M f.p) = finiteSpec f rm h m l := by
  obtain ⟨hw,good⟩ := three_window_correct i
  exact finite_window_correct _ _ _ _ _ _ fine hw good

end DotDesign.Packer
