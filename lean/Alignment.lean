import Operands

namespace DotDesign

/-- Tops are relative to a common fine lattice. A slot contains up to p
significant bits and its nonzero magnitude has leading position t. -/
structure Slot (x : Term) (t p : Nat) : Prop where
  lower : 2^t ≤ x.mag
  upper : x.mag < 2^(t+1)
  integral : 2^(t+1-p) ∣ x.mag

structure Inputs (h m l : Term) (H M L p : Nat) : Prop where
  hslot : Slot h H p
  mslot : Slot m M p
  lslot : Slot l L p
  hm : m.mag ≤ h.mag
  ml : l.mag ≤ m.mag
  HM : M ≤ H
  ML : L ≤ M
  padded : p+1 ≤ L
  precision : 0 < p

def Leading (h m : Term) (H M : Nat) : Prop :=
  H ≤ M+1 ∨ (H=M+2 ∧ h.neg ≠ m.neg)

def Lower (h m : Term) (H M : Nat) : Prop :=
  M+3 ≤ H ∨ (H=M+2 ∧ h.neg = m.neg)

theorem dispatch (h m : Term) (H M : Nat) :
    ¬Leading h m H M ↔ Lower h m H M := by
  unfold Leading Lower; by_cases he : h.neg = m.neg <;> simp [he] <;> omega

def leadingCut (H M p : Nat) := if H=M+2 then H-(p+1) else H-p

/-- The two choices in finish_pair. A nonzero odd significand is wider
than p+1 exactly when the high magnitude is off the narrow grid. -/
def finalCut (x y : Term) (T p : Nat) :=
  if x.neg=y.neg ∧ 2^(T-p) ∣ x.mag then T-p else T-(p+1)

def HeadBounds (w : Window) (p : Nat) : Prop :=
  w.head < 2^(p+2) ∧ (w.sticky = true → 2^p ≤ w.head)

private theorem on_coarser_implies_finer {n u v : Nat} (h : u ≤ v) (hx : 2^v ∣ n) :
    2^u ∣ n := Nat.dvd_trans (Nat.pow_dvd_pow 2 h) hx

private theorem head_upper {x : Term} {u w : Nat} (hx : x.mag < 2^(u+w)) :
    (windowAt x u).head < 2^w := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos u)).2
  simpa [Nat.pow_add,Nat.mul_comm] using hx

private theorem head_lower {x : Term} {u w : Nat} (hx : 2^(u+w) ≤ x.mag) :
    2^w ≤ (windowAt x u).head := by
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos u)).2
  simpa [Nat.pow_add,Nat.mul_comm] using hx

private theorem sum_grid {x y : Term} {u : Nat} (hx : 2^u ∣ x.mag) (hy : 2^u ∣ y.mag) :
    2^u ∣ (x.plusOrdered y).mag := by
  simp only [Term.plusOrdered]
  split
  · exact Nat.dvd_add hx hy
  · exact Nat.dvd_sub hx hy

private theorem sum_le (x y : Term) : (x.plusOrdered y).mag ≤ x.mag+y.mag := by
  change (if x.neg=y.neg then x.mag+y.mag else x.mag-y.mag) ≤ _
  split <;> omega

private theorem head_operation (x y : Term) (u : Nat) (hx : 2^u ∣ x.mag) (dom : y.mag ≤ x.mag) :
    addHeads x.neg (x.mag/2^u) (windowAt y u) = windowAt (x.plusOrdered y) u := by
  have hr := Nat.mul_div_cancel' hx
  simpa [hr] using heads_correct x.neg (x.mag/2^u) y u (by simpa [hr] using dom)

theorem leading_basis {h m l H M L p} (i : Inputs h m l H M L p) :
    2^(M+1-p) ∣ (h.plusOrdered m).mag :=
  sum_grid (on_coarser_implies_finer (by have := i.HM; omega) i.hslot.integral) i.mslot.integral

/-- Machine-level exactness of the first add, its head width and the signed sum. -/
theorem leading_stage {h m l H M L p} (i : Inputs h m l H M L p)
    (route : Leading h m H M) :
    let u := leadingCut H M p
    let s := h.plusOrdered m
    let w := addHeads h.neg (h.mag/2^u) (windowAt m u)
    w = windowAt s u ∧ w.sticky = false ∧ w.head < 2^(p+2) ∧
      s.value = h.value+m.value := by
  let u := leadingCut H M p
  have pad := i.padded; have ml := i.ML; have hm := i.HM
  have hu : u ≤ M+1-p := by unfold u leadingCut; rcases route with hr | ⟨hr,_⟩ <;> split <;> omega
  have ha := on_coarser_implies_finer (Nat.le_trans hu (by omega)) i.hslot.integral
  have hs := on_coarser_implies_finer hu (leading_basis i)
  dsimp only
  rw [head_operation _ _ _ ha i.hm]
  refine ⟨rfl,?_,head_upper ?_,ordered_sum_value _ _ i.hm⟩
  · simp [windowAt,Nat.mod_eq_zero_of_dvd hs]
  · change (h.plusOrdered m).mag < 2^(u+(p+2))
    have hmax := i.hslot.upper; have mmax := i.hm
    by_cases gap : H=M+2
    · have opp : h.neg ≠ m.neg := by rcases route with hr | hr; omega; exact hr.2
      have e : u+(p+2) = H+1 := by simp [u,leadingCut,gap]; omega
      rw [e]; have ordered := i.hm; simp only [Term.plusOrdered,if_neg opp]; omega
    · have e : u+(p+2) = H+2 := by simp [u,leadingCut,gap]; omega
      rw [e,Nat.pow_succ]; have := sum_le h m; omega

/-- If the leading partial cancels below the third operand, division by the
middle slot's least-bit weight recovers the entire partial in p columns. -/
theorem cancellation_below_third {h m l H M L p} (i : Inputs h m l H M L p)
    (below : (h.plusOrdered m).mag ≤ l.mag) :
    let s := h.plusOrdered m
    2^(M+1-p) ∣ s.mag ∧ s.mag/2^(M+1-p) < 2^p ∧ 2^(s.mag.log2+1-p) ∣ s.mag := by
  let s := h.plusOrdered m
  have small : s.mag < 2^(M+1) := by dsimp [s]; have := i.mslot.upper; have := i.ml; omega
  have base := leading_basis i
  refine ⟨base,?_,?_⟩
  · apply head_upper (x := s)
    rwa [show (M+1-p)+p = M+1 by have := i.ML; have := i.padded; omega]
  · by_cases z : s.mag=0
    · change 2^(s.mag.log2+1-p) ∣ s.mag; simp [z]
    · change 2^(s.mag.log2+1-p) ∣ s.mag
      have := (Nat.log2_lt z).2 small
      exact on_coarser_implies_finer (by omega) base

/-- The shift by M+1-p for the small pair always divides the finest
permitted final grid, and its signed sum cannot dominate the large term. -/
theorem lower_geometry {h m l H M L p} (i : Inputs h m l H M L p)
    (route : Lower h m H M) :
    let s := m.plusOrdered l
    2^(M+1-p) ∣ 2^(H-(p+1)) ∧ s.mag < h.mag ∧
      (if H=M+2 then 2^H else 2^(H-1)) ≤ (h.plusOrdered s).mag := by
  have hm := i.hslot.lower; have mm := i.mslot.upper; have ml := i.ml
  have sm := sum_le m l
  have sup : (m.plusOrdered l).mag < 2^(M+2) := by rw [Nat.pow_succ]; omega
  have gap : M+2 ≤ H := by rcases route with hr | hr; omega; omega
  refine ⟨Nat.pow_dvd_pow 2 (by omega),?_,?_⟩
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) gap; omega
  · dsimp only
    rcases route with far | ⟨two,same⟩
    · rw [if_neg (by omega : H ≠ M+2)]
      have half := Nat.pow_le_pow_right (by decide : 0 < 2) (show M+2 ≤ H-1 by omega)
      have double : 2^H = 2^(H-1)*2 := by rw [← Nat.pow_succ, show (H-1).succ=H by omega]
      change _ ≤ if h.neg = (m.plusOrdered l).neg then h.mag+(m.plusOrdered l).mag else h.mag-(m.plusOrdered l).mag
      split <;> omega
    · rw [if_pos two]; change _ ≤ if h.neg = m.neg then _ else _
      rw [if_pos same]; omega

theorem lower_stage {h m l H M L p} (i : Inputs h m l H M L p) :
    let u := M+1-p
    let s := m.plusOrdered l
    let w := addHeads m.neg (m.mag/2^u) (windowAt l u)
    w = windowAt s u ∧ w.head < 2^(p+1) ∧ s.value = m.value+l.value := by
  dsimp only; rw [head_operation _ _ _ i.mslot.integral i.ml]
  refine ⟨rfl,head_upper ?_,ordered_sum_value _ _ i.ml⟩
  have he : M+1-p+(p+1) = M+2 := by have := i.padded; have := i.ML; omega
  rw [he,Nat.pow_succ]; have := sum_le m l; have := i.ml; have := i.mslot.upper; omega

/-- The C++ bit_width comparison on an odd coefficient is the off-grid
test in finalCut. Both counts exclude sign. -/
theorem wide_odd_iff (n u p : Nat) (odd : n%2=1) :
    (¬ 2^(u+n.log2-p) ∣ n*2^u) ↔ p+1 < n.log2+1 := by
  have grid (k : Nat) : 2^k ∣ n*2^u ↔ k ≤ u := by
    constructor
    · intro d
      apply Classical.byContradiction; intro greater
      have d' : 2^(u+1) ∣ n*2^u := on_coarser_implies_finer (by omega) d
      rw [Nat.pow_succ,Nat.mul_comm (2^u) 2] at d'
      have hz := Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_right (Nat.two_pow_pos u) d')
      omega
    · exact fun h => Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 h) n
  rw [grid]; omega

private theorem actual_slot_top {x t p} (s : Slot x t p) : x.mag.log2=t := by
  have nz : x.mag ≠ 0 := by have := Nat.two_pow_pos t; have := s.lower; omega
  have := (Nat.le_log2 nz).2 s.lower
  have := (Nat.log2_lt nz).2 s.upper
  omega

private theorem prec_from_head {x : Term} {u w : Nat}
    (onGrid : 2^u ∣ x.mag) (bound : (windowAt x u).head < 2^w) :
    2^(x.mag.log2+1-w) ∣ x.mag := by
  by_cases z : x.mag=0
  · simp [z]
  · have cap := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos u)).1 bound
    rw [Nat.mul_comm,← Nat.pow_add] at cap
    have := (Nat.log2_lt z).2 cap
    exact on_coarser_implies_finer (by omega) onGrid

/-- A wide leading partial can take a same-sign third term without another
carry. Off the narrow grid forces T >= M+2 because the partial is still
integral on the middle operand's grid. -/
theorem leading_carry {h m l H M L p} (i : Inputs h m l H M L p)
    (route : Leading h m H M) (T : Nat) (off : ¬2^(T-p) ∣ (h.plusOrdered m).mag) :
    (h.plusOrdered m).mag+l.mag < 2^(T+1) := by
  have pos : M+2 ≤ T := by
    apply Classical.byContradiction; intro n; exact off (on_coarser_implies_finer (by omega) (leading_basis i))
  have hm := i.hslot.upper; have mm := i.mslot.upper; have ml := i.ml
  rcases route with close | ⟨gap,opp⟩
  · have lim := Nat.pow_le_pow_right (by decide : 0<2) (show H+1 ≤ M+2 by omega)
    have cap := Nat.pow_le_pow_right (by decide : 0<2) (show M+3 ≤ T+1 by omega)
    have := sum_le h m
    have d1 : 2^(M+2) = 2^(M+1)*2 := Nat.pow_succ ..
    have d2 : 2^(M+3) = 2^(M+2)*2 := Nat.pow_succ ..
    omega
  · have cap := Nat.pow_le_pow_right (by decide : 0<2) (show H+1 ≤ T+1 by omega)
    have ordered := i.hm; simp only [Term.plusOrdered,if_neg opp]; omega

private theorem final_bounds {x y : Term} {T p : Nat} (pad : p+1 ≤ T)
    (lo : 2^T ≤ x.mag) (hi : x.mag < 2^(T+1)) (dom : y.mag ≤ x.mag)
    (integral : 2^(T-(p+1)) ∣ x.mag)
    (carry : x.neg=y.neg → ¬2^(T-p) ∣ x.mag → x.mag+y.mag < 2^(T+1))
    (guard : x.neg≠y.neg → ¬2^(T-(p+1)) ∣ y.mag → 2^(T-1) ≤ x.mag-y.mag) :
    HeadBounds (windowAt (x.plusOrdered y) (finalCut x y T p)) p := by
  unfold finalCut HeadBounds
  split
  · rename_i narrow
    refine ⟨head_upper ?_,fun _ => head_lower ?_⟩ <;> simp only [Term.plusOrdered,if_pos narrow.1]
    · rw [show T-p+(p+2)=T+2 by omega,Nat.pow_succ]; omega
    · rw [show T-p+p=T by omega]; omega
  · rename_i wide
    have top : T-(p+1)+(p+2) = T+1 := by omega
    have last : T-(p+1)+p = T-1 := by omega
    by_cases same : x.neg=y.neg
    · have cap := carry same (fun h => wide ⟨same,h⟩)
      refine ⟨head_upper ?_,fun _ => head_lower ?_⟩ <;> simp only [Term.plusOrdered,if_pos same,top,last]
      · exact cap
      · have := Nat.pow_le_pow_right (by decide : 0<2) (show T-1 ≤ T by omega); omega
    · refine ⟨head_upper ?_,?_⟩
      · simp only [Term.plusOrdered,if_neg same,top]; omega
      · intro sticky
        by_cases onGrid : 2^(T-(p+1)) ∣ y.mag
        · have z := Nat.mod_eq_zero_of_dvd (sum_grid integral onGrid)
          simp [windowAt,z] at sticky
        · apply head_lower; simpa [last,Term.plusOrdered,same] using guard same onGrid

/-- For an exact smaller operand of at most p significant bits, an inexact
subtraction cannot lower the top by more than one. Adjacent-binade deep
cancellation is exact on the fine grid. -/
private theorem exact_guard {x y : Term} {T p : Nat} (lo : 2^T ≤ x.mag) (pad : p+1 ≤ T)
    (small : 2^(y.mag.log2+1-p) ∣ y.mag) (off : ¬2^(T-(p+1)) ∣ y.mag) :
    2^(T-1) ≤ x.mag-y.mag := by
  have away : T-(p+1) > y.mag.log2+1-p := by
    apply Classical.byContradiction; intro near; exact off (on_coarser_implies_finer (by omega) small)
  have nz : y.mag ≠ 0 := by intro z; simp [z] at off
  have below := (Nat.log2_lt nz).1 (show y.mag.log2 < T-1 by omega)
  have twice : 2^T = 2^(T-1)*2 := by rw [← Nat.pow_succ, show (T-1).succ=T by omega]
  omega

def sortedTwo (x y : Term) : Term × Term :=
  if x.mag < y.mag then (y,x) else (x,y)

/-- The final exact-input aligner as a head operation. -/
def finalExact (x y : Term) (p : Nat) : Window :=
  let u := finalCut x y x.mag.log2 p
  addHeads x.neg (x.mag/2^u) (windowAt y u)

private theorem exact_finish {x y : Term} {p : Nat} (dom : y.mag ≤ x.mag)
    (pad : p+1 ≤ x.mag.log2) (nz : x.mag ≠ 0)
    (big : 2^(x.mag.log2+1-(p+2)) ∣ x.mag) (small : 2^(y.mag.log2+1-p) ∣ y.mag)
    (carry : x.neg=y.neg → ¬2^(x.mag.log2-p) ∣ x.mag → x.mag+y.mag < 2^(x.mag.log2+1)) :
    finalExact x y p = windowAt (x.plusOrdered y) (finalCut x y x.mag.log2 p) ∧
    HeadBounds (finalExact x y p) p := by
  have fine : 2^(x.mag.log2-(p+1)) ∣ x.mag := by
    rwa [show x.mag.log2-(p+1)=x.mag.log2+1-(p+2) by omega]
  have integral : 2^(finalCut x y x.mag.log2 p) ∣ x.mag := by
    unfold finalCut; split
    · rename_i h; exact h.2
    · exact fine
  have lo := Nat.log2_self_le nz
  have hi := (Nat.log2_lt nz).1 (show x.mag.log2 < x.mag.log2+1 by omega)
  unfold finalExact; rw [head_operation _ _ _ integral dom]
  exact ⟨rfl,final_bounds pad lo hi dom fine carry (fun _ => exact_guard lo pad small)⟩

theorem leading_finish {h m l H M L p} (i : Inputs h m l H M L p) (route : Leading h m H M) :
    let pair := sortedTwo (h.plusOrdered m) l
    let x := pair.1
    let y := pair.2
    let w := finalExact x y p
    w = windowAt (x.plusOrdered y) (finalCut x y x.mag.log2 p) ∧ HeadBounds w p ∧
      (x.plusOrdered y).value = h.value+m.value+l.value := by
  have ltop := actual_slot_top i.lslot
  have lpos : l.mag ≠ 0 := by have := Nat.two_pow_pos L; have := i.lslot.lower; omega
  have sumv := ordered_sum_value h m i.hm
  dsimp only; unfold sortedTwo; split
  · rename_i swapped
    have cap := cancellation_below_third i (Nat.le_of_lt swapped)
    have lp := i.lslot.integral
    have r := exact_finish (x := l) (y := h.plusOrdered m) (p := p)
      (Nat.le_of_lt swapped) (by rw [ltop]; exact i.padded) lpos
      (on_coarser_implies_finer (by rw [ltop]; omega) lp) cap.2.2
      (fun _ off => False.elim (off (on_coarser_implies_finer (by rw [ltop]; omega) lp)))
    exact ⟨r.1,r.2,by rw [ordered_sum_value _ _ (Nat.le_of_lt swapped),sumv,Int.add_comm]⟩
  · rename_i keep
    have dom : l.mag ≤ (h.plusOrdered m).mag := by omega
    have spos : (h.plusOrdered m).mag ≠ 0 := by omega
    have sL : L ≤ (h.plusOrdered m).mag.log2 := (Nat.le_log2 spos).2 (Nat.le_trans i.lslot.lower dom)
    obtain ⟨he,hz,hq,_⟩ := leading_stage i route
    rw [he] at hz hq
    have onGrid := Nat.dvd_of_mod_eq_zero (by simpa [windowAt] using hz)
    have sp := prec_from_head onGrid hq
    have r := exact_finish dom (Nat.le_trans i.padded sL) spos sp
      (by rw [ltop]; exact i.lslot.integral) (fun _ => leading_carry i route _)
    exact ⟨r.1,r.2,by rw [ordered_sum_value _ _ dom,sumv]⟩

/-- Execute both addHeads operations and coarsen the first signed window;
the final head in this contract is computed only from the stage-one wires. -/
theorem lower_finish {h m l H M L p} (i : Inputs h m l H M L p) (route : Lower h m H M) :
    let s := m.plusOrdered l
    let b := M+1-p
    let u := finalCut h s H p
    let w₁ := addHeads m.neg (m.mag/2^b) (windowAt l b)
    let w₂ := addHeads h.neg (h.mag/2^u) (w₁.coarsen (u-b))
    w₂ = windowAt (h.plusOrdered s) u ∧ HeadBounds w₂ p ∧
      (h.plusOrdered s).value = h.value+m.value+l.value := by
  let s := m.plusOrdered l
  let b := M+1-p
  let u := finalCut h s H p
  obtain ⟨_,dom,size⟩ := lower_geometry i route
  have gap : M+2 ≤ H := by rcases route with g | g <;> omega
  have pad : p+1 ≤ H := Nat.le_trans i.padded (Nat.le_trans i.ML i.HM)
  have nest : b ≤ u := by unfold b u finalCut; split <;> omega
  have onGrid : 2^u ∣ h.mag := by
    apply on_coarser_implies_finer _ i.hslot.integral
    unfold u finalCut; split <;> omega
  have hcut : b+(u-b)=u := by omega
  obtain ⟨hw,_,sv⟩ := lower_stage i
  have eqn := signed_alignment h s _ b (u-b) hw (by rwa [hcut]) (Nat.le_of_lt dom)
  rw [hcut] at eqn
  dsimp only
  rw [eqn.1]
  refine ⟨rfl,?_,by rw [eqn.2,sv,Int.add_assoc]⟩
  apply final_bounds pad i.hslot.lower i.hslot.upper (Nat.le_of_lt dom)
  · exact on_coarser_implies_finer (by omega) i.hslot.integral
  · intro _ off; exact False.elim (off (on_coarser_implies_finer (by omega) i.hslot.integral))
  · intro opp _
    have ge : 2^(H-1) ≤ (h.plusOrdered s).mag := by
      change _ ≤ (h.plusOrdered (m.plusOrdered l)).mag
      split at size
      · exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) size
      · exact size
    change 2^(H-1) ≤ (if h.neg=s.neg then h.mag+s.mag else h.mag-s.mag) at ge
    rw [if_neg (show h.neg ≠ s.neg from opp)] at ge
    exact ge

/-- Denotation of a physical interface relative to the common fine lattice;
either stored sign denotes exact zero. -/
def Window.Represents (w : Window) (z : Int) : Prop :=
  w = windowAt ⟨w.neg,z.natAbs⟩ w.shift ∧ (Term.mk w.neg z.natAbs).value = z

theorem window_represents (x : Term) (u : Nat) : (windowAt x u).Represents x.value := by
  cases x with | mk s n => cases s <;> simp [Window.Represents,windowAt,Term.value]

/-- The exact large partial re-enters comparison in its original units. This
multiplication denotes its value; the datapath carries the head and shift. -/
def Window.restore (w : Window) : Term := ⟨w.neg, 2^w.shift*w.head⟩

theorem restore_exact {x : Term} {w : Window} {u : Nat} (hw : w=windowAt x u)
    (he : w.sticky=false) : w.restore=x := by
  subst w
  have onGrid := Nat.dvd_of_mod_eq_zero (by simpa [windowAt] using he)
  simp [Window.restore,windowAt,Nat.mul_div_cancel' onGrid]

/-- Sorted nonzero kernel. At exact zero on the small port, the final aligner
may still be evaluated; whole_bypass below covers the exact-wire shortcut. -/
def threeWindow (h m l : Term) (H M p : Nat) : Window :=
  if H≤M+1 ∨ (H=M+2 ∧ h.neg ≠ m.neg) then
    let u := leadingCut H M p
    let first := addHeads h.neg (h.mag/2^u) (windowAt m u)
    let pair := sortedTwo first.restore l
    finalExact pair.1 pair.2 p
  else
    let b := M+1-p
    let first := addHeads m.neg (m.mag/2^b) (windowAt l b)
    let u := finalCut h ⟨first.neg,0⟩ H p
    addHeads h.neg (h.mag/2^u) (first.coarsen (u-b))

theorem three_window_correct {h m l H M L p} (i : Inputs h m l H M L p) :
    let w := threeWindow h m l H M p
    w.Represents (h.value+m.value+l.value) ∧ HeadBounds w p := by
  dsimp only [threeWindow]
  split
  · rename_i cond
    have near : Leading h m H M := by simpa [Leading] using cond
    obtain ⟨w,ex,_,_⟩ := leading_stage i near
    rw [restore_exact w ex]
    obtain ⟨eqn,bound,real⟩ := leading_finish i near
    exact ⟨eqn ▸ real ▸ window_represents _ _,bound⟩
  · rename_i cond
    have far := (dispatch h m H M).1 (by simpa [Leading] using cond)
    obtain ⟨eqn,bound,real⟩ := lower_finish i far
    exact ⟨eqn ▸ real ▸ window_represents _ _,bound⟩

/-- Two surviving nonzero terms after removal of an input zero. -/
theorem two_input_bypass {x y : Term} {T U p : Nat} (sx : Slot x T p) (sy : Slot y U p)
    (pad : p+1 ≤ T) (dom : y.mag ≤ x.mag) :
    (finalExact x y p).Represents (x.value+y.value) ∧ HeadBounds (finalExact x y p) p := by
  have tx := actual_slot_top sx; have ty := actual_slot_top sy
  have nz : x.mag ≠ 0 := by have := Nat.two_pow_pos T; have := sx.lower; omega
  obtain ⟨eqn,bound⟩ := exact_finish dom (by rwa [tx]) nz
    (on_coarser_implies_finer (by rw [tx]; omega) sx.integral)
    (by rw [ty]; exact sy.integral)
    (fun _ off => False.elim (off (on_coarser_implies_finer (by rw [tx]; omega) sx.integral)))
  exact ⟨eqn ▸ (ordered_sum_value x y dom) ▸ window_represents _ _,bound⟩

theorem scaled_log2 (n u : Nat) (nz : n≠0) : (n*2^u).log2 = u+n.log2 := by
  have lo := Nat.mul_le_mul_right (2^u) (Nat.log2_self_le nz)
  have hi := Nat.mul_lt_mul_of_pos_right ((Nat.log2_lt nz).1 (Nat.lt_succ_self n.log2)) (Nat.two_pow_pos u)
  rw [← Nat.pow_add] at lo hi
  have nn := Nat.mul_ne_zero nz (Nat.ne_of_gt (Nat.two_pow_pos u))
  have low := (Nat.le_log2 nn).2 lo
  have high := (Nat.log2_lt nn).2 hi
  omega

/-- An arbitrary nonzero significand of at most p bits, including an
unnormalized subnormal coefficient, supplies the input slot hypotheses. -/
theorem slot_of_coefficient (s : Bool) (n u p : Nat) (nz : n ≠ 0) (size : n < 2^p) :
    Slot ⟨s,n*2^u⟩ (u+n.log2) p := by
  have nn := Nat.mul_ne_zero nz (Nat.ne_of_gt (Nat.two_pow_pos u))
  have top := scaled_log2 n u nz
  have small := (Nat.log2_lt nz).2 size
  refine ⟨(Nat.le_log2 nn).1 (by omega),(Nat.log2_lt nn).1 (by omega),?_⟩
  exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (by omega)) n

theorem product_slot (s : Bool) (a b u src p : Nat) (az : a≠0) (bz : b≠0)
    (aw : a<2^src) (bw : b<2^src) (expand : 2*src ≤ p) :
    Slot ⟨s,(a*b)*2^u⟩ (u+(a*b).log2) p := by
  apply slot_of_coefficient _ _ _ _ (Nat.mul_ne_zero az bz)
  have lt := Nat.mul_lt_mul_of_pos_right aw (show 0<b by omega)
  have le := Nat.mul_le_mul_left (2^src) (Nat.le_of_lt bw)
  have cap := Nat.pow_le_pow_right (by decide : 0<2) expand
  rw [← Nat.pow_add, show src+src=2*src by omega] at le
  omega

/-- Exact-wire branch when the small port represents zero. n is the
canonical odd coefficient delivered by exact(), or zero. The width premise
is divisibility at the precision cut, independent of the stored coefficient. -/
theorem whole_bypass (s : Bool) (n u p : Nat) (canonical : n=0 ∨ n%2=1)
    (precision : 2^((n*2^u).log2+1-(p+2)) ∣ n*2^u) :
    let x : Term := ⟨s,n*2^u⟩
    let w : Window := ⟨s,n,u,false⟩
    w.Represents x.value ∧ HeadBounds w p := by
  have eqn : windowAt ⟨s,n*2^u⟩ u = ⟨s,n,u,false⟩ := by
    simp [windowAt,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  refine ⟨eqn ▸ window_represents _ _,?_,by simp⟩
  change n < 2^(p+2)
  rcases canonical with z | odd
  · subst n; exact Nat.two_pow_pos _
  · have nz : n≠0 := by omega
    rw [scaled_log2 _ _ nz, show u+n.log2+1-(p+2) = u+n.log2-(p+1) by omega] at precision
    have iff := wide_odd_iff n u (p+1) odd
    apply (Nat.log2_lt nz).1; omega

theorem zero_head_iff {w : Window} {z : Int} {p : Nat} (hw : w.Represents z)
    (good : HeadBounds w p) : w.head=0 ↔ z=0 := by
  obtain ⟨h,_⟩ := hw
  have q := congrArg Window.head h
  have r := congrArg Window.sticky h
  simp only [windowAt] at q r
  constructor
  · intro zero
    have noTail : w.sticky=false := by
      cases hs : w.sticky
      · rfl
      · have := good.2 hs; have := Nat.two_pow_pos p; omega
    have remz : z.natAbs%2^w.shift=0 := by simpa [noTail] using r.symm
    have quotient : z.natAbs/2^w.shift = 0 := by omega
    have recov := Nat.div_add_mod z.natAbs (2^w.shift)
    rw [quotient,remz,Nat.mul_zero,Nat.zero_add] at recov
    exact Int.natAbs_eq_zero.mp recov.symm
  · intro hz; subst z; simpa using q

/-- For an inexact head the unlimited-exponent guard position top-p is
on the current grid or a coarser one. Its guard bit can therefore be read. -/
theorem guard_available {w : Window} {z : Int} {p : Nat} (hw : w.Represents z)
    (good : HeadBounds w p) (tail : w.sticky=true) : w.shift+p ≤ z.natAbs.log2 := by
  have q := congrArg Window.head hw.1
  simp only [windowAt] at q
  have h := good.2 tail
  rw [q] at h
  have ge := (Nat.le_div_iff_mul_le (Nat.two_pow_pos w.shift)).1 h
  rw [Nat.mul_comm,← Nat.pow_add] at ge
  have nz : z.natAbs≠0 := by have := Nat.two_pow_pos (w.shift+p); omega
  exact (Nat.le_log2 nz).2 ge

/-- The branch implemented by finite(): exact-zero uses operand metadata;
the packer path takes its sign from the signed window, including tiny outputs. -/
theorem finite_sign_refines (a b c : Term) (rm : Mode) (w : Window) (p : Nat)
    (hw : w.Represents (exactTotal a b c)) (good : HeadBounds w p) :
    (if w.head=0 then zeroSign a b c rm else w.neg) = resultSign a b c rm := by
  have iff := zero_head_iff hw good
  by_cases z : exactTotal a b c = 0
  · simp [iff.mpr z, resultSign, z]
  · rw [if_neg (fun h => z (iff.mp h)), nonzero_sign _ _ _ _ z]
    have hv := hw.2
    have nz : (exactTotal a b c).natAbs ≠ 0 := fun h => z (Int.natAbs_eq_zero.mp h)
    cases hs : w.neg <;> simp [Term.value,hs] at hv <;> simp <;> omega

end DotDesign
