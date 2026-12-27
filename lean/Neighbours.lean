import FinitePack

namespace DotDesign.Packer

/-- Decode the *unsigned* finite code to ticks, extending the infinity code
to its virtual finite neighbour. Only codes through f.inf are used. -/
def magnitudeTicks (f : Format) (code : Nat) : Nat :=
  let field := code/f.hidden
  let frac := code%f.hidden
  if field=0 then frac*2^f.q else (f.hidden+frac)*2^(f.q+(field-1))

theorem normal_code (f : Format) (b i : Nat) (lo : f.hidden≤i) (hi : i≤2*f.hidden) :
    magnitudeTicks f (b*f.hidden+i) = i*2^(f.q+b) := by
  have hpos : 0<f.hidden := Nat.two_pow_pos _
  by_cases carry : i=2*f.hidden
  · have code : b*f.hidden+i=(b+2)*f.hidden := by rw [Nat.add_mul]; omega
    have pw : 2^(f.q+(b+2-1))=2^(f.q+b)*2 := by
      rw [←Nat.pow_succ]; congr 1
    rw [code]
    simp [magnitudeTicks,Nat.mul_div_cancel _ hpos,pw,carry,Nat.mul_assoc,
      Nat.mul_left_comm,Nat.mul_comm,←Nat.add_assoc,Nat.pow_succ]
  · let j := i-f.hidden
    have jlo : j<f.hidden := by dsimp [j]; omega
    have decomp : b*f.hidden+i=j+(b+1)*f.hidden := by dsimp [j]; rw [Nat.add_mul]; simp; omega
    have field : (b*f.hidden+i)/f.hidden=b+1 := by
      rw [decomp,Nat.add_mul_div_right _ _ hpos,Nat.div_eq_of_lt jlo,Nat.zero_add]
    have frac : (b*f.hidden+i)%f.hidden=j := by simp [decomp,Nat.mod_eq_of_lt jlo]
    simp [magnitudeTicks,field,frac,show f.hidden+j=i by dsimp [j]; omega]

theorem subnormal_code (f : Format) (i : Nat) (hi : i≤f.hidden) :
    magnitudeTicks f i = i*2^f.q := by
  by_cases edge : i=f.hidden
  · have h := normal_code f 0 i (by omega) (by omega)
    simpa using h
  · have lt : i<f.hidden := by omega
    simp [magnitudeTicks,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]

theorem successive_codes_increase (f : Format) (code : Nat) :
    magnitudeTicks f code < magnitudeTicks f (code+1) := by
  have pos : 0<f.hidden := Nat.two_pow_pos _
  by_cases sub : code<f.hidden
  · rw [subnormal_code _ _ (by omega),subnormal_code _ _ (by omega)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.two_pow_pos _)
  · let b := code/f.hidden-1
    let i := f.hidden+code%f.hidden
    have field : 1 ≤ code/f.hidden := (Nat.le_div_iff_mul_le pos).2 (by omega)
    have decomp := Nat.div_add_mod code f.hidden
    have rem := Nat.mod_lt code pos
    have fact : b+1=code/f.hidden := by dsimp [b]; omega
    rw [←fact,Nat.mul_comm f.hidden,Nat.add_mul,Nat.one_mul] at decomp
    have rep : code=b*f.hidden+i := by dsimp [i]; omega
    have low : f.hidden≤i := by dsimp [i]; omega
    have high : i<2*f.hidden := by dsimp [i]; omega
    conv => lhs; rw [rep,normal_code f b i low (by omega)]
    conv => rhs; rw [rep,Nat.add_assoc,normal_code f b (i+1) (by omega) (by omega)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.two_pow_pos _)

theorem ordered_codes (f : Format) {a b : Nat} (lt : a<b) : magnitudeTicks f a < magnitudeTicks f b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases same : a=b
    · subst a; exact successive_codes_increase f b
    · exact Nat.lt_trans (ih (by omega)) (successive_codes_increase f b)

theorem virtual_endpoints (f : Format) :
    magnitudeTicks f 0=0 ∧ magnitudeTicks f f.hidden=2^f.first ∧
    magnitudeTicks f (f.inf-1) = 2^f.limit-2^(f.q+f.span) ∧
    magnitudeTicks f f.inf=2^f.limit := by
  have pos : 0<f.hidden := Nat.two_pow_pos _
  have last : f.inf-1=f.span*f.hidden+(2*f.hidden-1) := by
    unfold Format.inf; rw [Nat.add_mul]; omega
  have virtual : f.inf=f.span*f.hidden+2*f.hidden := by unfold Format.inf; rw [Nat.add_mul]
  have power : 2^f.limit = (2*f.hidden)*2^(f.q+f.span) := by
    unfold Format.limit Format.first Format.hidden
    rw [←Nat.pow_succ',← Nat.pow_add]; congr 1; omega
  refine ⟨by rw [subnormal_code f 0 (by omega),Nat.zero_mul],?_,?_,?_⟩
  · rw [subnormal_code f _ (by omega)]
    unfold Format.first Format.hidden; rw [← Nat.pow_add,Nat.add_comm]
  · rw [last,normal_code _ _ _ (by omega) (by omega),power,Nat.mul_sub_right_distrib,Nat.one_mul]
  · rw [virtual,normal_code _ _ _ (by omega) (by omega),power]

/-- For every finite-bin input the two arithmetical candidates are consecutive
destination encodings. The upper candidate may be the virtual successor. -/
theorem adjacent_codes (f : Format) (n : Nat) (fine : 2≤f.q) (fb : 0<f.fb)
    (below : n < 2^f.limit) :
    let t := n.log2
    let stride := 2^(max (t-f.p) (f.q-1))*2
    let lo := n/stride
    let code := (t-f.first)*f.hidden+lo
    code+1≤f.inf ∧ magnitudeTicks f code=lo*stride ∧
    magnitudeTicks f (code+1)=(lo+1)*stride ∧ code%2=lo%2 ∧
    lo*stride≤n ∧ n<(lo+1)*stride := by
  dsimp only
  let t := n.log2
  let b := t-f.first
  let stride := 2^(max (t-f.p) (f.q-1))*2
  let lo := n/stride
  change b*f.hidden+lo+1≤f.inf ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  have pos : 0<stride := Nat.mul_pos (Nat.two_pow_pos _) (by decide)
  have bracket : lo*stride≤n ∧ n<(lo+1)*stride := by
    exact ⟨(Nat.le_div_iff_mul_le pos).1 (Nat.le_refl _),
      (Nat.div_lt_iff_lt_mul pos).1 (Nat.lt_succ_self _)⟩
  have even : f.hidden=2^(f.fb-1)*2 := by
    unfold Format.hidden; rw [←Nat.pow_succ]; congr 1; omega
  have parity : (b*f.hidden+lo)%2=lo%2 := by
    rw [even, ←Nat.mul_assoc,Nat.add_comm]; simp
  change b*f.hidden+lo+1≤f.inf ∧ magnitudeTicks f (b*f.hidden+lo)=lo*stride ∧
    magnitudeTicks f (b*f.hidden+lo+1)=(lo+1)*stride ∧ _
  by_cases sub : t<f.first
  · have exponent : t-f.p ≤ f.q-1 := by unfold Format.first Format.p at *; omega
    have step : stride=2^f.q := by
      unfold stride; rw [Nat.max_eq_right exponent, ← Nat.pow_succ]; congr 1; omega
    have bound : n < 2^f.first := by
      by_cases z : n=0
      · simpa [z] using Nat.two_pow_pos f.first
      · exact (Nat.log2_lt z).1 sub
    have hprod : f.hidden*stride=2^f.first := by
      rw [step]; unfold Format.hidden Format.first; rw [←Nat.pow_add,Nat.add_comm]
    have upper : lo<f.hidden := (Nat.div_lt_iff_lt_mul pos).2 (hprod ▸ bound)
    have off : b=0 := Nat.sub_eq_zero_of_le (by omega)
    have cap : f.hidden ≤ f.inf := Nat.le_mul_of_pos_left _ (show 0<f.span+2 by omega)
    simp only [off,Nat.zero_mul,Nat.zero_add]
    exact ⟨by omega,step ▸ subnormal_code f lo (by omega),
      step ▸ subnormal_code f (lo+1) (by omega),parity,bracket⟩
  · have valid : n≠0 := by
      intro z; have tz : t=0 := by simp [t,z]
      unfold Format.first at sub; omega
    have exponent : f.q-1 ≤ t-f.p := by unfold Format.first Format.p at *; omega
    have step : stride=2^(f.q+b) := by
      unfold stride; rw [Nat.max_eq_left exponent,←Nat.pow_succ]; congr 1
      unfold b Format.p Format.first at *; omega
    have origin : f.hidden*stride=2^t := by
      rw [step]; unfold Format.hidden; rw [←Nat.pow_add]; congr 1
      unfold b Format.first at *; omega
    have ceiling : (2*f.hidden)*stride=2^(t+1) := by
      rw [Nat.mul_assoc,origin,Nat.pow_succ']
    have l : f.hidden ≤ lo := (Nat.le_div_iff_mul_le pos).2 (origin ▸ Nat.log2_self_le valid)
    have u : lo<2*f.hidden := (Nat.div_lt_iff_lt_mul pos).2
      (ceiling ▸ (Nat.log2_lt valid).1 (Nat.lt_succ_self _))
    have top : t<f.limit := (Nat.log2_lt valid).2 below
    have expcap : b+2≤f.span+2 := by unfold b Format.limit at *; omega
    have cap := Nat.mul_le_mul_right f.hidden expcap
    rw [Nat.add_mul] at cap
    refine ⟨by unfold Format.inf; omega,?_,?_,parity,bracket⟩
    · rw [normal_code f b lo l (by omega),step]
    · rw [Nat.add_assoc,normal_code f b (lo+1) (by omega) (by omega),step]


/-- Pick from two successive words using decoded distances and the parity of
the actual lower word. -/
def byDistance (m : Rule) (code down up : Nat) : Bool :=
  match m with
  | .inward => false
  | .odd => decide (down≠0 ∧ code%2=0)
  | .outward => decide (down≠0)
  | .even => decide (up<down ∨ (up=down ∧ code%2=1))
  | .away => decide (up≤down)

theorem encoded_neighbour_choice (f : Format) (m : Rule) (n : Nat) (fine : 2≤f.q)
    (fb : 0<f.fb) (below : n<2^f.limit) :
    let g := max (n.log2-f.p) (f.q-1)
    let stride := 2^g*2
    let base := (n.log2-f.first)*f.hidden
    let code := base+n/stride
    let a := magnitudeTicks f code
    let b := magnitudeTicks f (code+1)
    let r := neighbour m n (2^g)
    (base+r.index,r.nx) = (code+(byDistance m code (n-a) (b-n)).toNat,decide (n≠a)) := by
  obtain ⟨_,low,high,parity,_,_⟩ := adjacent_codes f n fine fb below
  dsimp only
  let d := 2^(max (n.log2-f.p) (f.q-1))
  let stride := d*2
  let base := (n.log2-f.first)*f.hidden
  let code := base+n/stride
  change magnitudeTicks f code=n/stride*stride at low
  change magnitudeTicks f (code+1)=(n/stride+1)*stride at high
  change code%2=n/stride%2 at parity
  change (base+(neighbour m n d).index,(neighbour m n d).nx)=
    (code+(byDistance m code (n-magnitudeTicks f code) (magnitudeTicks f (code+1)-n)).toNat,
      decide (n≠magnitudeTicks f code))
  have eqn := Nat.div_add_mod n stride
  rw [Nat.mul_comm] at eqn
  rw [low, high,Nat.add_mul,Nat.one_mul]
  have down : n-n/stride*stride=n%stride := by omega
  have up : n/stride*stride+stride-n=stride-n%stride := by omega
  have nx : n≠n/stride*stride ↔ n%stride≠0 := by omega
  simp only [down,up,nx]
  cases m <;> simp [neighbour,byDistance,preferUpper,parity,code,Nat.add_assoc,stride]

/-- Finite nonzero oracle in terms of actual decoded neighbours. Its input is
the exact magnitude alone. Round-to-zero at the lower edge keeps s. -/
def decodedPack (f : Format) (rm : Mode) (s : Bool) (n : Nat) : Output :=
  let m := rule rm s
  if threshold m (2^f.limit) (2^(f.limit-f.p-1)) ≤ n then
    ⟨signedWord f s (saturation m f),5⟩
  else
    let g := max (n.log2-f.p) (f.q-1)
    let code := (n.log2-f.first)*f.hidden + n/(2^g*2)
    let a := magnitudeTicks f code
    let b := magnitudeTicks f (code+1)
    let chosen := code + (byDistance m code (n-a) (b-n)).toNat
    let tiny := n < threshold m (2^f.first) (2^(f.first-f.p-1))
    ⟨signedWord f s chosen, flags (decide (n≠a)) (decide tiny)⟩

theorem exact_decoded (f : Format) (rm : Mode) (s : Bool) (n : Nat)
    (fine : 2≤f.q) (fb : 0<f.fb) : exactPack f rm s n=decodedPack f rm s n := by
  unfold exactPack decodedPack; dsimp only
  split
  · rfl
  · rename_i ordinary
    have edge : threshold (rule rm s) (2^f.limit) (2^(f.limit-f.p-1)) ≤ 2^f.limit := by
      have := Nat.two_pow_pos f.limit; have := Nat.two_pow_pos (f.limit-f.p-1)
      cases rule rm s <;> simp only [threshold] <;> omega
    have choice := encoded_neighbour_choice f (rule rm s) n fine fb (by omega)
    have ⟨idx,nx⟩ := Prod.mk.inj choice
    rw [idx,nx]

theorem three_decoded_correct {h m l H M L} (f : Format) (rm : Mode) (fine : 2≤f.q)
    (fb : 0<f.fb) (i : Inputs h m l H M L f.p) :
    let z := exactTotal h m l
    finiteWindow f rm h m l (threeWindow h m l H M f.p) =
      if z=0 then ⟨signedWord f (zeroSign h m l rm) 0,0⟩
      else decodedPack f rm (decide (z<0)) z.natAbs := by
  rw [three_packed_correct f rm fine i]; unfold finiteSpec
  dsimp only; split
  · rfl
  · exact exact_decoded _ _ _ _ fine fb

/-- Architectural flags in NV, DZ, OF, UF, NX order. -/
def readFlags (word : Nat) := (word.testBit 4,word.testBit 3,word.testBit 2,
  word.testBit 1,word.testBit 0)

theorem pack_flag_fields {w : Window} {z : Int} (f : Format) (rm : Mode)
    (fine : 2≤f.q) (hw : w.Represents z) (good : HeadBounds w f.p) (nz : z≠0) :
    let n := z.natAbs
    let m := rule rm (decide (z<0))
    let over := decide (threshold m (2^f.limit) (2^(f.limit-f.p-1)) ≤ n)
    let tiny := decide (n < threshold m (2^f.first) (2^(f.first-f.p-1)))
    let nx := decide (n%(2^max (n.log2-f.p) (f.q-1)*2) ≠ 0)
    readFlags (packWindow f rm w).flags = (false,false,over,!over && tiny && nx,over || nx) := by
  rw [pack_correct f rm fine hw good nz]
  dsimp only
  unfold exactPack
  dsimp only
  split
  · rename_i ofl
    simp [ofl,readFlags] <;> decide
  · rename_i ofl
    simp only [ofl,decide_false, Bool.not_false,Bool.true_and,Bool.false_or,neighbour]
    generalize decide (z.natAbs % (2^max (z.natAbs.log2-f.p) (f.q-1)*2) ≠ 0) = nx
    generalize decide (z.natAbs < threshold (rule rm (decide (z<0))) (2^f.first)
      (2^(f.first-f.p-1))) = tiny
    cases nx <;> cases tiny <;> rfl

/-- The zero end of the first representable interval. Retaining the sign is
essential when the selected magnitude is zero. -/
theorem first_interval (f : Format) (rm : Mode) (s : Bool) (n : Nat)
    (fine : 2≤f.q) (frac : 0<f.fb) (nz : n≠0) (small : n<2^f.q) :
    exactPack f rm s n =
      ⟨signedWord f s (preferUpper (rule rm s) 0 n (2^f.q)).toNat,3⟩ := by
  let m := rule rm s
  have top := (Nat.log2_lt nz).2 small
  have p : f.p+1≤f.first := by unfold Format.first Format.p; omega
  have l : f.p+1≤f.limit := by unfold Format.limit; omega
  have sub : n.log2+1 < f.first := by unfold Format.first; omega
  have rt : roundedTop n.log2 f.p (exactFull m n f.p).index < f.first := by
    unfold roundedTop; split <;> omega
  have low := full_threshold m n f.p f.first nz (Nat.succ_pos _) p
  have high := full_threshold m n f.p f.limit nz (Nat.succ_pos _) l
  have tiny : n < threshold m (2^f.first) (2^(f.first-f.p-1)) := by omega
  have sep : f.first ≤ f.limit := by unfold Format.limit; omega
  have noOF : ¬threshold m (2^f.limit) (2^(f.limit-f.p-1)) ≤ n := by omega
  have g : n.log2-f.p ≤ f.q-1 := by omega
  have step : 2^(f.q-1)*2=2^f.q := by rw [←Nat.pow_succ]; congr 1; omega
  simp [exactPack,←show m=rule rm s from rfl,noOF,tiny,neighbour,Nat.max_eq_right g,step,
    Nat.sub_eq_zero_of_le (show n.log2≤f.first by omega), Nat.div_eq_of_lt small,
    Nat.mod_eq_of_lt small,nz,flags]


theorem neighbour_inexact (m : Rule) (n d : Nat) (dpos : 0<d) :
    (neighbour m n d).nx=true ↔ (neighbour m n d).index*(d*2) ≠ n := by
  have pos : 0<d*2 := by omega
  by_cases exactGrid : n%(d*2)=0
  · have exactValue := Nat.div_add_mod n (d*2)
    rw [exactGrid,Nat.add_zero,Nat.mul_comm] at exactValue
    cases m <;> simp [neighbour,preferUpper,exactGrid,Nat.ne_of_gt pos,exactValue]
  · have different : (neighbour m n d).index*(d*2)≠n := by
      intro h; apply exactGrid; rw [←h,Nat.mul_mod_left]
    exact iff_of_true (by simp [neighbour,exactGrid]) different

/-- Closed forms for the two boundaries in physical ticks. q is the
subnormal quantum, M is max-finite, and D is the last normal spacing. -/
theorem destination_thresholds (f : Format) (fine : 2≤f.q) :
    let q := 2^f.q
    let N := 2^f.first
    let V := 2^f.limit
    let M := magnitudeTicks f (f.inf-1)
    let D := 2^(f.q+f.span)
    let u := 2^(f.first-f.p-1)
    let o := 2^(f.limit-f.p-1)
    (threshold .inward N u, threshold .outward N u, threshold .even N u, threshold .away N u) =
      (N,N-q/2+1,N-q/4,N-q/4) ∧
    (threshold .inward V o, threshold .outward V o, threshold .even V o, threshold .away V o) =
      (V,M+1,M+D/2,M+D/2) := by
  dsimp only
  have ue : f.first-f.p-1=f.q-2 := by unfold Format.first Format.p; omega
  have oe : f.limit-f.p-1=f.q+f.span-1 := by unfold Format.limit Format.first Format.p; omega
  have q4 : 2^f.q=2^(f.q-2)*4 := by
    rw [show (4:Nat)=2^2 by decide,←Nat.pow_add]; congr 1; omega
  have d2 : 2^(f.q+f.span)=2^(f.q+f.span-1)*2 := by rw [←Nat.pow_succ]; congr 1; omega
  have fits : 2^(f.q+f.span) ≤ 2^f.limit := by
    apply Nat.pow_le_pow_right (by decide); unfold Format.limit Format.first; omega
  rw [(virtual_endpoints f).2.2.1]
  simp only [threshold,ue,oe,Prod.mk.injEq,true_and,and_true,eq_self]
  omega


/-- An ordinary rounded result stays strictly below the infinity encoding,
including the inward last interval just above max-finite. -/
theorem finite_code_bound (f : Format) (m : Rule) (n : Nat) (fine : 2≤f.q)
    (nz : n≠0) (noOF : n<threshold m (2^f.limit) (2^(f.limit-f.p-1))) :
    (n.log2-f.first)*f.hidden +
      (neighbour m n (2^max (n.log2-f.p) (f.q-1))).index < f.inf := by
  have minEdge : f.p+1≤f.first := by unfold Format.first Format.p; omega
  have limEdge : f.p+1≤f.limit := by unfold Format.limit; omega
  have lt : roundedTop n.log2 f.p (exactFull m n f.p).index<f.limit := by
    have := full_threshold m n f.p f.limit nz (Nat.succ_pos _) limEdge; omega
  have hp : 0<f.hidden := Nat.two_pow_pos _
  by_cases sub : n.log2<f.first
  · have g : n.log2-f.p ≤ f.q-1 := by unfold Format.first Format.p at *; omega
    have stride : 2^(f.q-1)*2=2^f.q := by rw [←Nat.pow_succ]; congr 1; omega
    have cap : f.hidden*(2^(f.q-1)*2)=2^f.first := by
      rw [stride,Nat.mul_comm]; exact (Nat.pow_add ..).symm
    have qlt := (Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.two_pow_pos (f.q-1)) (by decide))).2
      (cap ▸ (Nat.log2_lt nz).1 sub)
    have := (neighbour_bounds m n (2^(f.q-1))).2
    have inc : f.hidden < f.inf := by
      have h := Nat.mul_lt_mul_of_pos_right (show 1<f.span+2 by omega) hp
      simpa [Format.inf] using h
    simp only [Nat.sub_eq_zero_of_le (Nat.le_of_lt sub),Nat.zero_mul,Nat.zero_add,Nat.max_eq_right g]
    omega
  · have g : f.q-1 ≤ n.log2-f.p := by unfold Format.first Format.p at *; omega
    have pad : f.p≤n.log2 := by omega
    have eqn : exactFull m n f.p=neighbour m n (2^(n.log2-f.p)) := by simp [exactFull,Nat.not_lt.mpr pad]
    rw [Nat.max_eq_left g,←eqn]
    have bound := (unlimited_index_bounds f m nz).2
    have double : 2^f.p = 2*f.hidden := Nat.pow_succ' ..
    have room : n.log2-f.first ≤ f.span := by
      unfold roundedTop Format.limit at lt; omega
    have cap : f.inf=f.span*f.hidden+2*f.hidden := by unfold Format.inf; rw [Nat.add_mul]
    rw [cap]
    rw [double] at bound
    by_cases last : n.log2-f.first=f.span
    · have nc : (exactFull m n f.p).index ≠ 2*f.hidden := by
        intro carry; unfold roundedTop Format.limit at lt; simp [double,carry] at lt; omega
      rw [last]; omega
    · have h := Nat.mul_lt_mul_of_pos_right (show n.log2-f.first < f.span by omega) hp
      omega

end DotDesign.Packer
