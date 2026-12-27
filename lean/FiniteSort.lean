import RawFinite
namespace DotDesign.Raw

/-- Compare the C++ zero test, true tops and left-justified 32-bit words.
For nonzero n, countl_zero(n) = 31-floor(log2 n). -/
def Wire.top (x : Wire) := x.shift+x.n.log2
def Wire.left32 (x : Wire) := x.n * 2^(31-x.n.log2)
def Wire.less (x y : Wire) : Bool :=
  if x.n=0 ∨ y.n=0 then decide (x.n<y.n)
  else if x.top=y.top then decide (x.left32<y.left32) else decide (x.top<y.top)

theorem left32_bounds (x : Wire) (fit : x.n<2^32) (nz : x.n≠0) :
    2^31 ≤ x.left32 ∧ x.left32 < 2^32 := by
  have w := (Nat.log2_lt nz).2 fit
  have lo := Nat.mul_le_mul_right (2^(31-x.n.log2)) (Nat.log2_self_le nz)
  have hi := Nat.mul_lt_mul_of_pos_right ((Nat.log2_lt nz).1 (Nat.lt_succ_self _))
    (Nat.two_pow_pos (31-x.n.log2))
  rw [←Nat.pow_add,show x.n.log2+(31-x.n.log2)=31 by omega] at lo
  rw [←Nat.pow_add,show x.n.log2+1+(31-x.n.log2)=32 by omega] at hi
  exact ⟨lo,hi⟩

private theorem justify32 (x : Wire) (fit : x.n<2^32) (nz : x.n≠0) :
    x.left32*2^x.top=x.term.mag*2^31 := by
  have width := (Nat.log2_lt nz).2 fit
  unfold Wire.left32 Wire.top Wire.term
  simp only [Nat.mul_assoc,←Nat.pow_add]
  congr 2; omega

theorem wire_less_correct (x y : Wire) (xf : x.n<2^32) (yf : y.n<2^32) :
    x.less y=decide (x.term.mag<y.term.mag) := by
  by_cases a : x.n=0
  · simp [Wire.less,a,Wire.term,Nat.mul_eq_zero,Nat.ne_of_gt (Nat.two_pow_pos y.shift),Nat.pos_iff_ne_zero]
  by_cases b : y.n=0
  · simp [Wire.less,b,Wire.term]
  · have tx : x.term.mag.log2=x.top := scaled_log2 _ _ a
    have ty : y.term.mag.log2=y.top := scaled_log2 _ _ b
    have xn : x.term.mag≠0 := Nat.mul_ne_zero a (Nat.ne_of_gt (Nat.two_pow_pos _))
    have yn : y.term.mag≠0 := Nat.mul_ne_zero b (Nat.ne_of_gt (Nat.two_pow_pos _))
    unfold Wire.less
    simp only [a,b,or_self,if_false]
    by_cases eq : x.top=y.top
    · rw [if_pos eq]
      have xx := justify32 x xf a; have yy := justify32 y yf b
      rw [eq] at xx
      have cmp : x.left32*2^y.top < y.left32*2^y.top ↔ x.left32<y.left32 :=
        Nat.mul_lt_mul_right (Nat.two_pow_pos y.top)
      rw [xx,yy,Nat.mul_lt_mul_right (Nat.two_pow_pos 31)] at cmp
      simp [cmp]
    · rw [if_neg eq]
      by_cases ord : x.top<y.top
      · have h := (Nat.log2_lt xn).1 (tx ▸ ord)
        have k := Nat.log2_self_le yn; rw [ty] at k
        simp [ord,Nat.lt_of_lt_of_le h k]
      · have h := (Nat.log2_lt yn).1 (show y.term.mag.log2<x.top by omega)
        have k := Nat.log2_self_le xn; rw [tx] at k
        simp [ord,show ¬x.term.mag<y.term.mag by omega]

structure Triple (α : Type) where
  a : α
  b : α
  c : α
  deriving Repr, DecidableEq

def Triple.items (v : Triple α) := [v.a,v.b,v.c]
def Triple.map (f : α → β) (v : Triple α) : Triple β := ⟨f v.a,f v.b,f v.c⟩
def passAB (lt : α → α → Bool) (v : Triple α) : Triple α :=
  if lt v.a v.b then ⟨v.b,v.a,v.c⟩ else v
def passBC (lt : α → α → Bool) (v : Triple α) : Triple α :=
  if lt v.b v.c then ⟨v.a,v.c,v.b⟩ else v
def network (lt : α → α → Bool) (v : Triple α) := passAB lt (passBC lt (passAB lt v))
def lessTerm (x y : Term) := decide (x.mag<y.mag)

private theorem map_AB (v : Triple Wire) (h : ∀ x ∈ v.items, x.n<2^32) :
    (passAB Wire.less v).map Wire.term=passAB lessTerm (v.map Wire.term) ∧
    ∀ x ∈ (passAB Wire.less v).items, x.n<2^32 := by
  have e := wire_less_correct v.a v.b (h _ (by simp [Triple.items])) (h _ (by simp [Triple.items]))
  unfold passAB; simp only [Triple.map,lessTerm,e]
  split <;> simp_all [Triple.items,or_comm,or_left_comm]

private theorem map_BC (v : Triple Wire) (h : ∀ x ∈ v.items, x.n<2^32) :
    (passBC Wire.less v).map Wire.term=passBC lessTerm (v.map Wire.term) ∧
    ∀ x ∈ (passBC Wire.less v).items, x.n<2^32 := by
  have e := wire_less_correct v.b v.c (h _ (by simp [Triple.items])) (h _ (by simp [Triple.items]))
  unfold passBC; simp only [Triple.map,lessTerm,e]
  split <;> simp_all [Triple.items,or_comm,or_left_comm]

theorem wire_network (v : Triple Wire) (fit : ∀ x ∈ v.items, x.n<2^32) :
    (network Wire.less v).map Wire.term=network lessTerm (v.map Wire.term) := by
  obtain ⟨a,ha⟩ := map_AB _ fit
  obtain ⟨b,hb⟩ := map_BC _ ha
  obtain ⟨c,_⟩ := map_AB _ hb
  unfold network; rw [c,b,a]

def Triple.total (v : Triple Term) := exactTotal v.a v.b v.c
def Triple.zero (v : Triple Term) (m : Mode) := zeroSign v.a v.b v.c m

structure Preserved (v u : Triple Term) : Prop where
  perm : v.items.Perm u.items
  stable : ∀ k, v.items.filter (fun x => x.mag=k) = u.items.filter (fun x => x.mag=k)
  sum : v.total=u.total
  zero : ∀ m, v.zero m=u.zero m

private theorem preserved_refl (v : Triple Term) : Preserved v v :=
  ⟨List.Perm.refl _,fun _ => rfl,rfl,fun _ => rfl⟩

private theorem preserved_trans {v u t : Triple Term} (h : Preserved v u) (j : Preserved u t) :
    Preserved v t :=
  ⟨h.perm.trans j.perm,fun k => (h.stable k).trans (j.stable k),h.sum.trans j.sum,
    fun m => (h.zero m).trans (j.zero m)⟩

private theorem preserved_AB (v : Triple Term) : Preserved v (passAB lessTerm v) := by
  unfold passAB lessTerm; split
  · rename_i h; simp only [decide_eq_true_eq] at h
    refine ⟨List.Perm.swap _ _ _,?_,?_,?_⟩
    · intro k; by_cases a : v.a.mag=k <;> by_cases b : v.b.mag=k <;> simp_all [Triple.items]
    · simp [Triple.total,exactTotal,Int.add_comm]
    · intro m; simp [Triple.zero,zeroSign,show ¬(v.b.mag=0) by omega]
  · exact preserved_refl _

private theorem preserved_BC (v : Triple Term) : Preserved v (passBC lessTerm v) := by
  unfold passBC lessTerm; split
  · rename_i h; simp only [decide_eq_true_eq] at h
    refine ⟨List.Perm.cons _ (List.Perm.swap _ _ _),?_,?_,?_⟩
    · intro k; by_cases a : v.b.mag=k <;> by_cases b : v.c.mag=k <;> simp_all [Triple.items,List.filter_cons]
    · simp [Triple.total,exactTotal,Int.add_assoc,Int.add_comm,Int.add_left_comm]
    · intro m; simp [Triple.zero,zeroSign,show ¬(v.c.mag=0) by omega]
  · exact preserved_refl _

theorem stableSortInputs (v : Triple Term) :
    let t := network lessTerm v
    Preserved v t ∧ t.b.mag≤t.a.mag ∧ t.c.mag≤t.b.mag := by
  refine ⟨preserved_trans (preserved_AB v)
    (preserved_trans (preserved_BC _) (preserved_AB _)),?_⟩
  dsimp only [network,passAB,passBC,lessTerm]
  repeat' (split <;> simp_all)
  all_goals omega

end DotDesign.Raw
