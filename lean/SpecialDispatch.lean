import RawSpecials

namespace DotDesign.Raw.Special
open Packer

def Atom.sig (x : Atom) := decide (x.kind=.signaling)
def Atom.qnan (x : Atom) := decide (x.kind=.quiet)
def Atom.inf (x : Atom) := decide (x.kind=.inf)
def Atom.zero (x : Atom) := decide (x.kind=.zero)

/-- The multiplier lane propagates a synthetic signaling tag for zero times infinity. -/
def product (a b : Atom) : Atom :=
  ⟨if a.sig || b.sig || (a.inf && b.zero) || (b.inf && a.zero) then .signaling
   else if a.qnan || b.qnan then .quiet
   else if a.inf || b.inf then .inf
   else if a.zero || b.zero then .zero else .number, a.neg ^^ b.neg⟩

inductive Route | finite | nan (nv : Bool) | infinity (neg : Bool) deriving DecidableEq, Repr

/-- The finite shortcut precedes the three unordered masks of the C++ lane. -/
def selectMasks (finite invalid nan pos neg : Bool) : Route :=
  if finite then .finite
  else if nan || (pos && neg) then .nan (invalid || (!nan && pos && neg))
  else .infinity neg

def scan (x y z : Atom) : Route :=
  selectMasks (x.kind.finite && y.kind.finite && z.kind.finite)
    (x.sig || y.sig || z.sig) ((x.qnan || x.sig) || (y.qnan || y.sig) || (z.qnan || z.sig))
    ((x.inf && !x.neg) || (y.inf && !y.neg) || (z.inf && !z.neg))
    ((x.inf && x.neg) || (y.inf && y.neg) || (z.inf && z.neg))

/-- Architectural priority. Conflicts use the three individual pairs of infinities. -/
def opposed (i j k s t u : Bool) :=
  (i && j && (s != t)) || (i && k && (s != u)) || (j && k && (t != u))

def priority (bad quiet i j k s t u : Bool) : Route :=
  if bad then .nan true else if quiet then .nan false
  else if opposed i j k s t u then .nan true
  else if i then .infinity s else if j then .infinity t else if k then .infinity u else .finite

def badPair (a b : Atom) := a.sig || b.sig || (a.zero && b.inf) || (a.inf && b.zero)

/-- Five original field classifications. No product tags or lane masks enter here. -/
def architecturalRoute (a b c d e : Atom) : Route :=
  priority (badPair a b || badPair c d || e.sig)
    ((a.qnan || b.qnan) || (c.qnan || d.qnan) || e.qnan)
    (a.inf || b.inf) (c.inf || d.inf) e.inf (a.neg ^^ b.neg) (c.neg ^^ d.neg) e.neg

theorem product_class (a b : Atom) :
    (product a b).sig=badPair a b ∧
    (product a b).qnan=(!badPair a b && (a.qnan || b.qnan)) ∧
    (product a b).inf=(!badPair a b && !(a.qnan || b.qnan) && (a.inf || b.inf)) ∧
    (product a b).kind.finite=(a.kind.finite && b.kind.finite) ∧
    (product a b).neg=(a.neg ^^ b.neg) := by
  obtain ⟨a,sa⟩ := a; obtain ⟨b,sb⟩ := b
  cases a <;> cases b <;> decide +revert

private theorem masks_priority : ∀ bad q i j k s t u : Bool,
    selectMasks (!(bad || q || i || j || k)) bad (bad || q)
      ((i && !s) || (j && !t) || (k && !u)) ((i && s) || (j && t) || (k && u)) =
    priority bad q i j k s t u := by decide

theorem scan_priority (x y z : Atom) :
    scan x y z = priority (x.sig || y.sig || z.sig) (x.qnan || y.qnan || z.qnan)
      x.inf y.inf z.inf x.neg y.neg z.neg := by
  have finite : (x.kind.finite && y.kind.finite && z.kind.finite) =
      !((x.sig || y.sig || z.sig) || (x.qnan || y.qnan || z.qnan) || x.inf || y.inf || z.inf) := by
    obtain ⟨a,s⟩ := x; obtain ⟨b,t⟩ := y; obtain ⟨c,u⟩ := z
    cases a <;> cases b <;> cases c <;> rfl
  have nan : ((x.qnan || x.sig) || (y.qnan || y.sig) || (z.qnan || z.sig)) =
      ((x.sig || y.sig || z.sig) || (x.qnan || y.qnan || z.qnan)) := by ac_rfl
  unfold scan; rw [finite,nan]; exact masks_priority ..

private theorem drop_masks (v w z a b c i j k s t u : Bool) :
    priority (v || w || z) ((!v && a) || (!w && b) || c)
      (!v && !a && i) (!w && !b && j) k s t u =
    priority (v || w || z) (a || b || c) i j k s t u := by
  cases v <;> cases w <;> cases z <;> cases a <;> cases b <;> rfl

theorem product_scan_correct (a b c d e : Atom) :
    scan (product a b) (product c d) e = architecturalRoute a b c d e := by
  obtain ⟨s,q,i,_,n⟩ := product_class a b
  obtain ⟨t,r,j,_,m⟩ := product_class c d
  rw [scan_priority,s,t,q,r,i,j,n,m]
  exact drop_masks ..

theorem invalid_precedes (a b c d e : Atom) (h : (badPair a b || badPair c d || e.sig)=true) :
    scan (product a b) (product c d) e=.nan true := by
  simp only [product_scan_correct,architecturalRoute,priority,h,if_true]

theorem quiet_precedes_conflict (a b c d e : Atom) (clean : (badPair a b || badPair c d || e.sig)=false)
    (q : ((a.qnan || b.qnan) || (c.qnan || d.qnan) || e.qnan)=true) :
    scan (product a b) (product c d) e=.nan false := by
  simp [product_scan_correct,architecturalRoute,priority,clean,q]

theorem infinities_after_nans (a b c d e : Atom)
    (clean : (badPair a b || badPair c d || e.sig)=false)
    (q : ((a.qnan || b.qnan) || (c.qnan || d.qnan) || e.qnan)=false) :
    let i := a.inf || b.inf
    let j := c.inf || d.inf
    let s := a.neg ^^ b.neg
    let t := c.neg ^^ d.neg
    scan (product a b) (product c d) e =
      if opposed i j e.inf s t e.neg then .nan true else
      if i then .infinity s else if j then .infinity t else if e.inf then .infinity e.neg else .finite := by
  simp [product_scan_correct,architecturalRoute,priority,clean,q]

theorem scan_finite (x y z : Atom) :
    scan x y z=.finite ↔ x.kind.finite=true ∧ y.kind.finite=true ∧ z.kind.finite=true := by
  unfold scan selectMasks
  split
  · simp_all
  · split <;> simp_all

def Valid (k : PairId) (r : Words) : Prop :=
  r.a<2*k.source.signBit ∧ r.b<2*k.source.signBit ∧ r.c<2*k.source.signBit ∧
  r.d<2*k.source.signBit ∧ r.e<2*k.dest.signBit

def laneRoute (k : PairId) (r : Words) : Route :=
  scan (product (decode k.source r.a) (decode k.source r.b))
    (product (decode k.source r.c) (decode k.source r.d)) (decode k.dest r.e)

def originalRoute (k : PairId) (r : Words) : Route :=
  architecturalRoute (fields k.source r.a) (fields k.source r.b)
    (fields k.source r.c) (fields k.source r.d) (fields k.dest r.e)

theorem route_correct (k : PairId) (r : Words) (valid : Valid k r) : laneRoute k r=originalRoute k r := by
  have sizes : 0<k.source.fb ∧ 0<k.dest.fb := by cases k <;> decide
  obtain ⟨a,b,c,d,e⟩ := valid
  simp only [laneRoute,originalRoute,product_scan_correct,decode_agrees k.source _ sizes.1 a,
    decode_agrees k.source _ sizes.1 b,decode_agrees k.source _ sizes.1 c,
    decode_agrees k.source _ sizes.1 d,decode_agrees k.dest _ sizes.2 e]

theorem finite_domain (k : PairId) (r : Words) (valid : Valid k r) :
    laneRoute k r=.finite ↔ InDomain k r := by
  obtain ⟨a,b,c,d,e⟩ := valid
  simp only [laneRoute,scan_finite,(product_class _ _).2.2.2.1,Bool.and_eq_true,
    finite_branch _ _ a,finite_branch _ _ b,finite_branch _ _ c,finite_branch _ _ d,
    finite_branch _ _ e,InDomain,and_assoc]

def renderLane (f : Format) (route : Route) (finite : Output) : Output :=
  match route with
  | .finite => finite
  | .nan nv => ⟨f.inf+2^(f.fb-1),nv.toNat*16⟩
  | .infinity neg => ⟨signedWord f neg f.inf,0⟩

/-- Destination words built directly from the scalar encoding parameters. -/
def renderSpec (f : Scalar) (route : Route) (finite : Output) : Output :=
  match route with
  | .finite => finite
  | .nan nv => ⟨infCode f + quietBit f,if nv then 16 else 0⟩
  | .infinity neg => ⟨(if neg then f.signBit else 0)+infCode f,0⟩

theorem exceptional_encoding (k : PairId) (route : Route) (v : Output) :
    renderLane k.pack route v=renderSpec k.dest route v := by
  cases route with
  | finite => rfl
  | nan nv => cases k <;> cases nv <;> rfl
  | infinity s => cases k <;> cases s <;> rfl

theorem canonical_nan_fields (k : PairId) (nv : Bool) (v : Output) :
    let out := renderLane k.pack (.nan nv) v
    decode k.dest out.word=⟨.quiet,false⟩ ∧ payload k.dest out.word=0 ∧
    out.word=infCode k.dest+quietBit k.dest ∧ out.word<2*k.dest.signBit ∧ out.flags=if nv then 16 else 0 := by
  cases k <;> cases nv <;> dsimp only [renderLane] <;> decide

theorem infinity_fields (k : PairId) (s : Bool) (v : Output) :
    let out := renderLane k.pack (.infinity s) v
    decode k.dest out.word=⟨.inf,s⟩ ∧ fraction k.dest out.word=0 ∧ out.word<2*k.dest.signBit ∧ out.flags=0 := by
  cases k <;> cases s <;> dsimp only [renderLane] <;> decide

def evaluate (k : PairId) (rm : Mode) (r : Words) :=
  renderLane k.pack (laneRoute k r) (finiteLane k rm r)

def architecture (k : PairId) (rm : Mode) (r : Words) :=
  renderSpec k.dest (originalRoute k r) (physicalAnswer k rm r)

private theorem render_congr (f : Scalar) (route : Route) (v w : Output)
    (finite : route=.finite → v=w) : renderSpec f route v=renderSpec f route w := by
  cases route with
  | finite => exact finite rfl
  | nan _ => rfl
  | infinity _ => rfl

theorem all_words_to_architecture (k : PairId) (rm : Mode) (r : Words) (valid : Valid k r) :
    evaluate k rm r=architecture k rm r := by
  refine (exceptional_encoding k _ _).trans ?_
  unfold architecture
  refine (render_congr k.dest (laneRoute k r) _ (physicalAnswer k rm r) ?_).trans
    (congrArg (fun route => renderSpec k.dest route (physicalAnswer k rm r)) (route_correct k r valid))
  intro hf
  have domain := (finite_domain k r valid).1 hf
  exact Option.some.inj (by
    simpa only [evaluateFinite,if_pos domain] using raw_words_to_neighbours k rm r domain)

end DotDesign.Raw.Special
