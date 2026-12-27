import FiniteSort
namespace DotDesign.Raw
open Packer

/-- For zero, the original sign is still present but a leading one is unnecessary. -/
def Ready (p : Nat) (x : Term) : Prop := x.mag≠0 →
  Slot x x.mag.log2 p ∧ p+1 ≤ x.mag.log2

private theorem sortedSlots {v : Triple Term} {p : Nat} (nz : v.c.mag≠0)
    (ab : v.b.mag≤v.a.mag) (bc : v.c.mag≤v.b.mag) (pp : 0<p)
    (r : ∀ x∈v.items, Ready p x) : Inputs v.a v.b v.c v.a.mag.log2 v.b.mag.log2 v.c.mag.log2 p := by
  have a := (r v.a (by simp [Triple.items])) (by omega)
  have b := (r v.b (by simp [Triple.items])) (by omega)
  have c := (r v.c (by simp [Triple.items])) nz
  exact ⟨a.1,b.1,c.1,ab,bc,(Nat.le_log2 (by omega)).2 (Nat.le_trans b.1.lower ab),
    (Nat.le_log2 (by omega)).2 (Nat.le_trans c.1.lower bc),c.2,pp⟩

def wholeTerm (x : Term) : Window := ⟨x.neg,(strip x.mag).1,(strip x.mag).2,false⟩

theorem whole_canonical (x : Wire) (odd : x.n%2=1) : wholeTerm x.term=⟨x.neg,x.n,x.shift,false⟩ := by
  have parts (u : Nat) : strip (x.n*2^u)=(x.n,u) := by
    induction u with
    | zero => simp only [Nat.pow_zero,Nat.mul_one]; rw [strip]; simp [odd]
    | succ u ih =>
      have nz := Nat.mul_ne_zero (show x.n≠0 by omega) (Nat.ne_of_gt (Nat.two_pow_pos u))
      rw [Nat.pow_succ, ←Nat.mul_assoc,strip]
      simp [nz,Nat.mul_eq_zero,ih]
  simp [wholeTerm,Wire.term,parts]

private theorem whole_valid (x : Term) (p : Nat) (ready : Ready p x) :
    (wholeTerm x).Represents x.value ∧ HeadBounds (wholeTerm x) p := by
  let n := (strip x.mag).1
  let u := (strip x.mag).2
  have eqn : n*2^u=x.mag := (strip_spec _).1
  have canonical : n=0 ∨ n%2=1 := by
    rcases (strip_spec x.mag).2 with z|o
    · exact Or.inl (by have := Nat.two_pow_pos u; rw [z,Nat.mul_eq_zero] at eqn; omega)
    · exact Or.inr o
  have prec : 2^(x.mag.log2+1-(p+2)) ∣ x.mag := by
    by_cases z : x.mag=0
    · simp [z]
    · exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) ((ready z).1.integral)
  have bridge := whole_bypass x.neg n u p canonical (by rwa [eqn])
  dsimp only at bridge; rw [eqn] at bridge
  exact bridge

private theorem zero_value {t : Term} (z : t.mag=0) : t.value=0 := by simp [Term.value,z]
theorem empty_iff (t : Term) (u : Nat) :
    (windowAt t u).head=0 ∧ (windowAt t u).sticky=false ↔ t.mag=0 := by
  simp only [windowAt,decide_eq_false_iff_not,Decidable.not_not]
  constructor
  · intro ⟨q,r⟩; have h := Nat.div_add_mod t.mag (2^u); simp_all
  · intro z; simp [z]

def compressHead (w : Window) : Wire :=
  let a := strip w.head
  ⟨w.neg,a.1,w.shift+a.2⟩

theorem leading_partial_comparator {h m : Term} {low : Wire} {H M L p}
    (i : Inputs h m low.term H M L p) (leading : Leading h m H M)
    (width : p+2≤32) (fit : low.n<2^32) :
    let u := leadingCut H M p
    let first := addHeads h.neg (h.mag/2^u) (windowAt m u)
    (compressHead first).less low = decide ((h.plusOrdered m).mag < low.term.mag) := by
  dsimp only
  let u := leadingCut H M p
  let first := addHeads h.neg (h.mag/2^u) (windowAt m u)
  obtain ⟨hw,ex,bound,_⟩ := leading_stage i leading
  have real : first.restore=h.plusOrdered m := restore_exact hw ex
  have spec := (strip_spec first.head).1
  have le := Nat.le_mul_of_pos_right (strip first.head).1 (Nat.two_pow_pos (strip first.head).2)
  rw [spec] at le
  have size : (compressHead first).n < 2^32 := Nat.lt_of_le_of_lt le
    (Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) width))
  have mag : (compressHead first).term.mag=first.restore.mag := by
    change (strip first.head).1*2^(first.shift+(strip first.head).2) = 2^first.shift*first.head
    rw [Nat.pow_add,Nat.mul_left_comm, spec]
  change (compressHead first).less low=_
  rw [wire_less_correct _ _ size fit,mag,real]

/-- Same two stage-one port choices as threeWindow. The small-port test
precedes the final aligner, as it does in accumulate(). -/
def threeExec (h m l : Term) (H M p : Nat) : Window :=
  if H≤M+1 ∨ (H=M+2 ∧ h.neg≠m.neg) then
    let u := leadingCut H M p
    let first := addHeads h.neg (h.mag/2^u) (windowAt m u)
    let pair := sortedTwo first.restore l
    if pair.2.mag=0 then wholeTerm pair.1 else finalExact pair.1 pair.2 p
  else
    let b := M+1-p
    let first := addHeads m.neg (m.mag/2^b) (windowAt l b)
    if first.head=0 ∧ first.sticky=false then wholeTerm h else
    let u := finalCut h ⟨first.neg,0⟩ H p
    addHeads h.neg (h.mag/2^u) (first.coarsen (u-b))

/-- Either execute the previously proved final aligner, or expose an exact
original operand whose complementary pair sums to zero. -/
theorem final_shortcut {h m l H M L p} (i : Inputs h m l H M L p)
    (hr : Ready p h) (lr : Ready p l) :
    let w := threeExec h m l H M p
    w=threeWindow h m l H M p ∨ (w.Represents (exactTotal h m l) ∧ HeadBounds w p) := by
  unfold threeExec threeWindow
  split
  · rename_i cond
    have route : Leading h m H M := cond
    obtain ⟨hw,ex,_,total⟩ := leading_stage i route
    dsimp only
    rw [restore_exact hw ex]
    split
    · rename_i zero
      have nz : l.mag≠0 := by have := i.lslot.lower; have := Nat.two_pow_pos L; omega
      unfold sortedTwo at zero ⊢
      split at zero
      · rename_i swap; right
        have sum : (h.plusOrdered m).value=0 := zero_value zero
        have val : exactTotal h m l=l.value := by unfold exactTotal; omega
        simpa [swap,val] using whole_valid l p lr
      · exact False.elim (nz zero)
    · exact Or.inl rfl
  · rename_i cond
    dsimp only
    split
    · rename_i empty
      obtain ⟨eqn,_,real⟩ := lower_stage i
      rw [eqn] at empty
      have val := zero_value ((empty_iff ..).mp empty)
      have total : exactTotal h m l=h.value := by unfold exactTotal; omega
      exact Or.inr (total ▸ whole_valid h p hr)
    · exact Or.inl rfl

def sortedExec (v : Triple Term) (p : Nat) : Window :=
  if v.c.mag=0 then
    if v.b.mag=0 then wholeTerm v.a else finalExact v.a v.b p
  else threeExec v.a v.b v.c v.a.mag.log2 v.b.mag.log2 p

def neighbourResult (f : Format) (rm : Mode) (v : Triple Term) : Output :=
  if v.total=0 then ⟨signedWord f (v.zero rm) 0,0⟩
  else decodedPack f rm (decide (v.total<0)) v.total.natAbs

private theorem pack_valid (f : Format) (rm : Mode) (v : Triple Term) (w : Window) (fine : 2≤f.q)
    (fb : 0<f.fb) (hw : w.Represents v.total ∧ HeadBounds w f.p) :
    finiteWindow f rm v.a v.b v.c w=neighbourResult f rm v := by
  rw [finite_window_correct _ _ _ _ _ _ fine hw.1 hw.2]
  unfold finiteSpec neighbourResult Triple.total Triple.zero
  dsimp only; split
  · rfl
  · exact exact_decoded _ _ _ _ fine fb

theorem zeroBypassDispatch (f : Format) (rm : Mode) (v : Triple Term)
    (fine : 2≤f.q) (fb : 0<f.fb) (ab : v.b.mag≤v.a.mag) (bc : v.c.mag≤v.b.mag)
    (r : ∀ x∈v.items, Ready f.p x) :
    finiteWindow f rm v.a v.b v.c (sortedExec v f.p) = neighbourResult f rm v := by
  have hr := r v.a (by simp [Triple.items])
  have mr := r v.b (by simp [Triple.items])
  have lr := r v.c (by simp [Triple.items])
  unfold sortedExec
  split
  · rename_i low
    have lv := zero_value low
    apply pack_valid _ _ _ _ fine fb
    split
    · rename_i mid
      have mv := zero_value mid
      simpa [Triple.total,exactTotal,lv,mv] using whole_valid v.a f.p hr
    · rename_i mid
      have h := hr (by omega)
      simpa [Triple.total,exactTotal,lv] using two_input_bypass h.1 (mr mid).1 h.2 ab
  · rename_i nz
    have i := sortedSlots (p := f.p) nz ab bc (Nat.succ_pos f.fb) r
    rcases final_shortcut i hr lr with eq|valid
    · rw [eq]; exact three_decoded_correct _ _ fine fb i
    · exact pack_valid _ _ _ _ fine fb valid

end DotDesign.Raw
