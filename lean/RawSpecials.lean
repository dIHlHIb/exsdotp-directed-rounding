import FiniteInputs

namespace DotDesign.Raw.Special
open Packer

/-- Zero and nonzero are the two finite subclasses used by the product lane. -/
inductive Kind | zero | number | inf | quiet | signaling deriving DecidableEq, Repr
structure Atom where
  kind : Kind
  neg : Bool
  deriving DecidableEq, Repr

def Kind.finite : Kind → Bool | .zero | .number => true | _ => false
def infCode (f : Scalar) := (2^f.eb-1)*f.hidden
def quietBit (f : Scalar) := 2^(f.fb-1)
def payload (f : Scalar) (w : Nat) := fraction f w % quietBit f

/-- Magnitude comparison and a bit test, as in unpack. -/
def decode (f : Scalar) (w : Nat) : Atom :=
  ⟨if magnitude f w ≥ infCode f then
      if fraction f w=0 then .inf
      else if (fraction f w).testBit (f.fb-1) then .quiet else .signaling
    else if magnitude f w=0 then .zero else .number, negative f w⟩

/-- Architectural fields sliced directly from the unsigned word. -/
def fields (f : Scalar) (w : Nat) : Atom :=
  let exp := w/f.hidden % 2^f.eb
  let frac := w%f.hidden
  ⟨if exp=2^f.eb-1 then
      if frac=0 then .inf else if frac<quietBit f then .signaling else .quiet
    else if exp=0 ∧ frac=0 then .zero else .number, decide (w/f.signBit=1)⟩

private theorem hidden_eq (f : Scalar) (pos : 0<f.fb) : f.hidden=quietBit f*2 := by
  exact (congrArg (2^·) (show f.fb=f.fb-1+1 by omega)).trans (Nat.pow_succ ..)

theorem quiet_payload (f : Scalar) (w : Nat) (pos : 0<f.fb) :
    (fraction f w).testBit (f.fb-1) = decide (quietBit f ≤ fraction f w) ∧
    fraction f w = (if (fraction f w).testBit (f.fb-1) then quietBit f else 0) + payload f w ∧
    payload f w < quietBit f := by
  let x := fraction f w
  let q := quietBit f
  have qp : 0<q := Nat.two_pow_pos _
  have width : f.hidden=q*2 := hidden_eq f pos
  have bound : x<q*2 := width ▸ (Nat.mod_lt _ (Nat.two_pow_pos f.fb) : x<f.hidden)
  have hi : x/q<2 := (Nat.div_lt_iff_lt_mul qp).2 (by omega)
  have qr := Nat.div_add_mod x q
  change x.testBit (f.fb-1)=decide (q≤x) ∧ x=(if x.testBit (f.fb-1) then q else 0)+x%q ∧ x%q<q
  rw [Nat.testBit_to_div_mod]
  change decide (x/q%2=1)=_ ∧ x=(if decide (x/q%2=1) then q else 0)+x%q ∧ _
  rw [Nat.mod_eq_of_lt hi]
  by_cases h : q≤x
  · have lo := (Nat.le_div_iff_mul_le qp).2 (show 1*q≤x by omega)
    have eq : x/q=1 := by omega
    simp [eq,h] at qr ⊢
    exact ⟨qr.symm,Nat.mod_lt _ qp⟩
  · have eq := Nat.div_eq_of_lt (show x<q by omega)
    simp [eq,h,Nat.mod_eq_of_lt (show x<q by omega)]
    omega

private theorem mag_facts (f : Scalar) (w : Nat) :
    (magnitude f w ≥ infCode f ↔ field f w=2^f.eb-1) ∧
    (magnitude f w=0 ↔ field f w=0 ∧ fraction f w=0) ∧ field f w<2^f.eb := by
  have hp : 0<f.hidden := Nat.two_pow_pos _
  have cap : magnitude f w < 2^f.eb*f.hidden := Nat.mod_lt _ (Nat.mul_pos (Nat.two_pow_pos _) hp)
  have e : field f w<2^f.eb := (Nat.div_lt_iff_lt_mul hp).2 cap
  have edge : 2^f.eb-1≤field f w ↔ infCode f≤magnitude f w := Nat.le_div_iff_mul_le hp
  refine ⟨by omega,?_,e⟩
  unfold field fraction
  constructor
  · intro h; simp [h]
  · rintro ⟨h,j⟩
    simpa [h,j] using (Nat.div_add_mod (magnitude f w) f.hidden).symm

theorem decode_agrees (f : Scalar) (w : Nat) (pos : 0<f.fb) (fits : w<2*f.signBit) :
    decode f w=fields f w := by
  obtain ⟨s,e,m⟩ := raw_slices f w fits
  have sign : negative f w=decide (w/f.signBit=1) := by rw [←s]; cases negative f w <;> rfl
  obtain ⟨sp,z,_⟩ := mag_facts f w
  simp only [decode,fields,←e,←m,sp,z,sign,(quiet_payload f w pos).1]
  by_cases h : fraction f w<quietBit f
  · simp [h,Nat.not_le.mpr h]
  · simp [h,Nat.le_of_not_lt h]

theorem finite_branch (f : Scalar) (w : Nat) (fits : w<2*f.signBit) :
    (decode f w).kind.finite=true ↔ FiniteWord f w := by
  obtain ⟨sp,_,cap⟩ := mag_facts f w
  unfold decode FiniteWord
  simp only [fits,true_and,sp]
  split
  · split <;> first | split <;> simp_all [Kind.finite] | simp_all [Kind.finite]
  · split <;> simp_all [Kind.finite] <;> omega

/-- Exactly one of the five disjoint field regions contains each valid word. -/
def Region (f : Scalar) (w : Nat) (c : Kind) : Prop :=
  let e := w/f.hidden % 2^f.eb
  let m := w%f.hidden
  let sp := e=2^f.eb-1
  match c with
  | .zero => ¬sp ∧ e=0 ∧ m=0
  | .number => ¬sp ∧ ¬(e=0 ∧ m=0)
  | .inf => sp ∧ m=0
  | .quiet => sp ∧ m≠0 ∧ ¬m<quietBit f
  | .signaling => sp ∧ m≠0 ∧ m<quietBit f

theorem class_iff_region (f : Scalar) (w : Nat) (pos : 0<f.fb) (fits : w<2*f.signBit) (c : Kind) :
    (decode f w).kind=c ↔ Region f w c := by
  rw [decode_agrees _ _ pos fits]
  unfold fields Region
  dsimp only
  cases c <;> (repeat' split) <;> simp_all

theorem unique_region (f : Scalar) (w : Nat) (pos : 0<f.fb) (fits : w<2*f.signBit) :
    ∃ c, Region f w c ∧ ∀ other, Region f w other → other=c := by
  refine ⟨(decode f w).kind,(class_iff_region _ _ pos fits _).1 rfl,?_⟩
  intro other h; exact ((class_iff_region _ _ pos fits _).2 h).symm

theorem sign_and_payload (f : Scalar) (w : Nat) (fits : w<2*f.signBit) :
    (decode f w).neg.toNat=w/f.signBit ∧ payload f w=(w%f.hidden)%quietBit f :=
  ⟨(raw_slices f w fits).1,congrArg (· % quietBit f) (raw_slices f w fits).2.2⟩

theorem finite_zero_coefficient (f : Scalar) (w : Nat) (fin : FiniteWord f w) :
    (decode f w).kind=.zero ↔ (unpack f w).coeff.mag=0 := by
  obtain ⟨sp,z,_⟩ := mag_facts f w
  have below : ¬magnitude f w ≥ infCode f := fun h => (Nat.ne_of_lt fin.2) (sp.1 h)
  rw [(rawFiniteDecode fin).2.2.2.2.1,←z]
  simp only [decode,if_neg below]
  split <;> simp_all

def withSign (f : Scalar) (s : Bool) (mag : Nat) := (if s then f.signBit else 0)+mag

private theorem unsigned_part (f : Scalar) (s : Bool) (m : Nat) (bound : m<f.signBit) :
    magnitude f (withSign f s m)=m ∧ negative f (withSign f s m)=s ∧ withSign f s m<2*f.signBit := by
  cases s <;> simp [magnitude,negative,withSign,Nat.mod_eq_of_lt bound] <;> omega

/-- Build a special word with either sign and an arbitrary full fraction. -/
theorem special_fields (f : Scalar) (s : Bool) (m : Nat) (pos : 0<f.fb) (bound : m<f.hidden) :
    let w := withSign f s (infCode f+m)
    w<2*f.signBit ∧ decode f w =
      ⟨if m=0 then .inf else if quietBit f≤m then .quiet else .signaling,s⟩ ∧
      payload f w=m%quietBit f := by
  have edge : infCode f+f.hidden=f.signBit := by
    have e := Nat.two_pow_pos f.eb
    unfold infCode Scalar.signBit
    rw [←Nat.succ_mul]
    exact congrArg (· * f.hidden) (show (2^f.eb-1).succ=2^f.eb by omega)
  obtain ⟨hm,hs,fit⟩ := unsigned_part f s (infCode f+m) (by omega)
  have frac : fraction f (withSign f s (infCode f+m))=m := by
    rw [fraction,hm,infCode,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt bound]
  have bit := (quiet_payload f (withSign f s (infCode f+m)) pos).1
  rw [frac] at bit
  exact ⟨fit,by simp only [decode,hm,hs,frac,bit,decide_eq_true_eq,Nat.le_add_right,if_true],
    congrArg (· % quietBit f) frac⟩

theorem paired_nan_payloads (f : Scalar) (s : Bool) (lo : Nat) (pos : 0<f.fb)
    (nz : 0<lo) (low : lo<quietBit f) :
    let sw := withSign f s (infCode f+lo)
    let qw := withSign f s (infCode f+(quietBit f+lo))
    decode f sw=⟨.signaling,s⟩ ∧ decode f qw=⟨.quiet,s⟩ ∧ payload f sw=lo ∧ payload f qw=lo := by
  have width := hidden_eq f pos
  have a := special_fields f s lo pos (by omega)
  have b := special_fields f s (quietBit f+lo) pos (by omega)
  simpa [Nat.ne_of_gt nz,Nat.not_le.mpr low,Nat.mod_eq_of_lt low,
    show quietBit f+lo≠0 by omega] using And.intro a.2.1 (And.intro b.2.1 (And.intro a.2.2 b.2.2))

theorem signed_zeros (f : Scalar) (s : Bool) (expPos : 0<f.eb) :
    decode f (withSign f s 0)=⟨.zero,s⟩ := by
  have cap : 0<f.signBit := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  obtain ⟨hm,hs,_⟩ := unsigned_part f s 0 cap
  have e : 1<2^f.eb := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤f.eb by omega)
  have edge : 0<infCode f := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  simp [decode,hm,hs,Nat.not_le.mpr edge]

end DotDesign.Raw.Special
