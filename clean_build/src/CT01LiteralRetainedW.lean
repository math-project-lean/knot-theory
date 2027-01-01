import CT01CurrentAmbientRetainedOpenSDR
import CT01CurrentAmbientOverlapInclusionsV4
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01LiteralRetainedW
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceEndpointContracts SourceActualCapAttachment SourceTruncatedCollarGluing SourceActualTwoCapGluing001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053

private def clipCTClockAtSelectedCommonClock (L : ℝ) (hL : 0 ≤ L) (u : unitInterval) (t : EndTime) : EndTime :=
  ⟨(1-u.val)*t.val + u.val * min t.val L,
    add_nonneg (mul_nonneg (sub_nonneg.mpr u.property.2) t.property)
      (mul_nonneg u.property.1 (le_min t.property hL))⟩

private theorem clipCTClock_continuousAtSelectedCommonClock (L : ℝ) (hL : 0 ≤ L) :
    Continuous (fun p : EndTime × unitInterval => clipCTClockAtSelectedCommonClock L hL p.2 p.1) := by
  have a : Continuous (fun p : EndTime × unitInterval => p.2.val) := continuous_subtype_val.comp continuous_snd
  have b : Continuous (fun p : EndTime × unitInterval => p.1.val) := continuous_subtype_val.comp continuous_fst
  exact (((continuous_const.sub a).mul b).add (a.mul (b.min continuous_const))).subtype_mk _

private def ct01ClipPathsAtSelectedCommonClock {M : Type} [TopologicalSpace M] (A : Set M) (L : ℝ) (hL : 0 ≤ L) :
    M ⊕ (A × EndTime) → C(unitInterval,Attach M A) :=
  Sum.elim (fun p => ContinuousMap.const _ (core A p))
    (fun q => ⟨fun u => endMap A (q.1,clipCTClockAtSelectedCommonClock L hL u q.2),
      (continuous_quot_mk.comp continuous_inr).comp
        (continuous_const.prodMk ((clipCTClock_continuousAtSelectedCommonClock L hL).comp
          (continuous_const.prodMk continuous_id)))⟩)

private theorem ct01ClipPaths_continuousAtSelectedCommonClock
    {M : Type} [TopologicalSpace M] (A : Set M) (L : ℝ) (hL : 0 ≤ L) : Continuous (ct01ClipPathsAtSelectedCommonClock A L hL) := by
  apply Continuous.sumElim
  · apply ContinuousMap.continuous_of_continuous_uncurry
    exact (core_continuous A).comp continuous_fst
  · apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_quot_mk.comp continuous_inr).comp
      (continuous_fst.fst.prodMk ((clipCTClock_continuousAtSelectedCommonClock L hL).comp
        (continuous_fst.snd.prodMk continuous_snd)))

private theorem ct01ClipPaths_respectsAtSelectedCommonClock
    {M : Type} [TopologicalSpace M] (A : Set M) (L : ℝ) (hL : 0 ≤ L) {a b : M ⊕ (A × EndTime)}
    (e : Relation.EqvGen (seam A) a b) : ct01ClipPathsAtSelectedCommonClock A L hL a = ct01ClipPathsAtSelectedCommonClock A L hL b := by
  induction e with
  | rel a b ab =>
    obtain ⟨p,rfl,rfl⟩ := ab
    ext u
    have z : clipCTClockAtSelectedCommonClock L hL u endTimeZero = endTimeZero := Subtype.ext (by change (1-u.val)*0 + u.val*min 0 L = 0; simp [min_eq_left hL])
    change core A p.val = endMap A (p,clipCTClockAtSelectedCommonClock L hL u endTimeZero)
    rw [z,← core_eq_end_zero]
  | refl a => rfl
  | symm a b e he => exact he.symm
  | trans a b c e₁ e₂ he₁ he₂ => exact he₁.trans he₂

private def ct01AttachClipAtSelectedCommonClock {M : Type} [TopologicalSpace M] (A : Set M) (L : ℝ) (hL : 0 ≤ L) :
    C(Attach M A × unitInterval,Attach M A) :=
  (⟨Quotient.lift (ct01ClipPathsAtSelectedCommonClock A L hL) (fun _ _ e => ct01ClipPaths_respectsAtSelectedCommonClock A L hL e),
    (ct01ClipPaths_continuousAtSelectedCommonClock A L hL).quotient_lift
      (fun _ _ e => ct01ClipPaths_respectsAtSelectedCommonClock A L hL e)⟩ : C(Attach M A,C(unitInterval,Attach M A))).uncurry

open CT01CurrentAmbientRetainedOpenSDR CT01CurrentActualAmbientOpenCover
open CT01CurrentAmbientOverlapInclusionsV4 CT01CurrentFixedClockSeamHomeomorph
open SourceActualIncomingAttachment001
open KnotHolonomy.Dots.Development.ImmersedCobordism (UnitS3)
open SourceOpenCollarGluing
attribute [local instance] quotientTopology

private def collapseAttach {M : Type*} [TopologicalSpace M] (A : Set M) : C(Attach M A,M) := by
  let f : M ⊕ (A × EndTime) → M := Sum.elim id (fun t => t.1.val)
  have cf : Continuous f := continuous_id.sumElim (continuous_subtype_val.comp continuous_fst)
  have ef {a b} (e : Relation.EqvGen (seam A) a b) : f a = f b := by
    induction e with
    | rel a b ab =>
      obtain ⟨p,rfl,rfl⟩ := ab
      rfl
    | refl a => rfl
    | symm a b _ he => exact he.symm
    | trans a b c _ _ he₁ he₂ => exact he₁.trans he₂
  exact ⟨Quotient.lift f (fun _ _ e => ef e),cf.quotient_lift (fun _ _ e => ef e)⟩

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "W" => GlobalBlowup d.disk
local notation "M" => capAttachmentOriginalPiece x d G
local notation "U" => ↥(ambientRetainedOpen x d G)
local notation "B" => AmbientBoundary d.disk
local notation "Clock" => capAttachmentTimeOpen x d
local notation "E" => ct01CurrentRetainedOpenChart x d G
local notation "C₀" => collapseAttach B

/-- The literal A4 W inclusion into the retained open, not a new model. -/
def actual_CT01_retained_W_inclusion :
    let := actualAmbientTopology x d G
    C(W,U) := by
  let := actualAmbientTopology x d G
  have hin (w : W) : ambientCore d.disk w ∈ (M : Set (Ambient d.disk)) := by
    change (0 : ℝ) < (1+capAttachmentWidth x d)+1
    linarith [capAttachmentWidth_pos x d]
  let e := E
  exact (⟨e,e.continuous⟩ : C(M,U)).comp
    ⟨fun w => ⟨ambientCore d.disk w,hin w⟩,(Completion.core_continuous _).subtype_mk _⟩

/-- Continuous retraction itself, followed by the chart's actual inverse. -/
def actual_CT01_retained_W_collapse :
    let := actualAmbientTopology x d G
    C(U,W) := by
  let := actualAmbientTopology x d G
  let e := E
  let c := C₀
  exact c.comp ⟨fun p => (e.symm p).val,continuous_subtype_val.comp e.symm.continuous⟩

private def nativeClipToW :
    C(Ambient d.disk × unitInterval,Ambient d.disk) :=
  ct01AttachClipAtSelectedCommonClock B 0 le_rfl

/-- The native retained open strongly retracts onto the literal GlobalBlowup. -/
theorem actual_CT01_retained_W_strong :
    let := actualAmbientTopology x d G
    let i := actual_CT01_retained_W_inclusion x d G
    ∃ (r : C(U,W)) (H : C(unitInterval × U,U)), Function.LeftInverse r i ∧
      (∀ p,H (0,p) = p) ∧ (∀ p,H (1,p) = i (r p)) ∧ (∀ u p,H (u,i p) = i p) := by
  let := actualAmbientTopology x d G
  let D := nativeClipToW x d
  let e := E
  have htime (p : Ambient d.disk) (u : unitInterval) :
      actualAttachedTime d.disk (D (p,u)) ≤ actualAttachedTime d.disk p := by
    induction p using Quotient.inductionOn with
    | h a =>
      rcases a with w|⟨b,s⟩
      · exact le_rfl
      · change (1-u.val)*s.val + u.val * min s.val 0 ≤ s.val
        rw [min_eq_right s.property]
        nlinarith [mul_nonneg u.property.1 s.property]
  have hinside (z : unitInterval × M) : D (z.2.val,z.1) ∈ (M : Set (Ambient d.disk)) :=
    (htime z.2.val z.1).trans_lt z.2.property
  let H : C(unitInterval × M,M) :=
    ⟨fun z => ⟨D (z.2.val,z.1),hinside z⟩,
      (D.continuous.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)).subtype_mk _⟩
  let A : C(U,M) := ⟨e.symm,e.symm.continuous⟩
  let H' : C(unitInterval × U,U) :=
    (⟨e,e.continuous⟩ : C(M,U)).comp (H.comp (ContinuousMap.fst.prodMk (A.comp ContinuousMap.snd)))
  have hz (p : Ambient d.disk) : D (p,0) = p := by
    induction p using Quotient.inductionOn with
    | h a =>
      rcases a with w|⟨b,s⟩
      · rfl
      · change ambientEnd d.disk (b,clipCTClockAtSelectedCommonClock 0 le_rfl 0 s) = _
        have hh : clipCTClockAtSelectedCommonClock 0 le_rfl 0 s = s := Subtype.ext (by
          change (1-(0:ℝ))*s.val + (0:ℝ)*min s.val 0 = s.val; simp)
        rw [hh]; rfl
  have ho (p : Ambient d.disk) : D (p,1) = ambientCore d.disk (C₀ p) := by
    induction p using Quotient.inductionOn with
    | h a =>
      rcases a with w|⟨b,s⟩
      · rfl
      · change ambientEnd d.disk (b,clipCTClockAtSelectedCommonClock 0 le_rfl 1 s) =
          ambientCore d.disk b.val
        have hh : clipCTClockAtSelectedCommonClock 0 le_rfl 1 s = endTimeZero := Subtype.ext (by
          change (1-(1:ℝ))*s.val + (1:ℝ)*min s.val 0 = 0
          simp)
        rw [hh]
        exact (core_eq_end_zero B b).symm
  refine ⟨actual_CT01_retained_W_collapse x d G,H',?_,?_,?_,?_⟩
  · intro w
    change C₀ (e.symm (e ⟨ambientCore d.disk w,_⟩)).val = w
    rw [e.symm_apply_apply]
    rfl
  · intro p
    change e ⟨D ((e.symm p).val,0),_⟩ = p
    calc
      _ = e (e.symm p) := congrArg e (Subtype.ext (hz (e.symm p).val))
      _ = p := e.apply_symm_apply p
  · intro p
    change e ⟨D ((e.symm p).val,1),_⟩ =
      e ⟨ambientCore d.disk (C₀ (e.symm p).val),_⟩
    exact congrArg e (Subtype.ext (ho (e.symm p).val))
  · intro u w
    change e ⟨D ((e.symm (e ⟨ambientCore d.disk w,_⟩)).val,u),_⟩ =
      e ⟨ambientCore d.disk w,_⟩
    simp only [e.symm_apply_apply]
    rfl

/-- At the unchanged clock the original W inclusion literally factors
through the already selected physical retained truncation. -/
theorem actual_CT01_W_through_clock_core (t : Clock) (w : W) :
    let := actualAmbientTopology x d G
    (ct01CurrentRetainedOpenCoreInclusion x d G t)
      ⟨ambientCore d.disk w,by
        change (0:ℝ) ≤ 2+t.val
        linarith [t.property.1]⟩ =
      actual_CT01_retained_W_inclusion x d G w := by
  let := actualAmbientTopology x d G
  rfl

/-- On the literal retained endpoint carrier, collapse keeps its exact native
boundary point for every retained allowed clock (including the chosen seam). -/
theorem actual_CT01_retained_W_end_model (b : B) (s : EndTime)
    (hs : ambientEnd d.disk (b,s) ∈ (M : Set (Ambient d.disk))) :
    let := actualAmbientTopology x d G
    actual_CT01_retained_W_collapse x d G (E ⟨ambientEnd d.disk (b,s),hs⟩) = b.val := by
  let := actualAmbientTopology x d G
  let e := E
  change C₀ (e.symm (e ⟨ambientEnd d.disk (b,s),hs⟩)).val = _
  rw [e.symm_apply_apply]
  rfl

/-- Both retained endpoints return the literal original boundary points,
with the same outgoing/incoming arm labels as the checked physical seam. -/
theorem actual_CT01_W_two_arm_posted_seam (t : Clock) (θ : UnitS3) :
    let := actualAmbientTopology x d G
    actual_CT01_retained_W_collapse x d G
        (E (actualTwoCapOriginalPoint x d G (.inl (θ,t)))) = (outerBoundary d.disk θ).val ∧
    actual_CT01_retained_W_collapse x d G
        (E (actualTwoCapOriginalPoint x d G (.inr (θ,t)))) = (innerBoundary d.disk θ).val := by
  let := actualAmbientTopology x d G
  constructor
  · let b := outerBoundary d.disk θ
    let s : EndTime := ⟨2+t.val,by change 0 ≤ (2:ℝ)+t.val; linarith [t.property.1]⟩
    have h : (actualTwoCapOriginalPoint x d G (.inl (θ,t))).val = ambientEnd d.disk (b,s) := rfl
    have hs : ambientEnd d.disk (b,s) ∈ (M : Set (Ambient d.disk)) := h ▸ (actualTwoCapOriginalPoint x d G (.inl (θ,t))).property
    have he : actualTwoCapOriginalPoint x d G (.inl (θ,t)) = ⟨ambientEnd d.disk (b,s),hs⟩ := Subtype.ext h
    rw [he]
    exact actual_CT01_retained_W_end_model x d G b s hs
  · let b := innerBoundary d.disk θ
    let s : EndTime := ⟨2+t.val,by change 0 ≤ (2:ℝ)+t.val; linarith [t.property.1]⟩
    have h : (actualTwoCapOriginalPoint x d G (.inr (θ,t))).val = ambientEnd d.disk (b,s) := rfl
    have hs : ambientEnd d.disk (b,s) ∈ (M : Set (Ambient d.disk)) := h ▸ (actualTwoCapOriginalPoint x d G (.inr (θ,t))).property
    have he : actualTwoCapOriginalPoint x d G (.inr (θ,t)) = ⟨ambientEnd d.disk (b,s),hs⟩ := Subtype.ext h
    rw [he]
    exact actual_CT01_retained_W_end_model x d G b s hs

#print axioms actual_CT01_retained_W_inclusion
#print axioms actual_CT01_retained_W_collapse
#print axioms actual_CT01_retained_W_strong
#print axioms actual_CT01_W_through_clock_core
#print axioms actual_CT01_retained_W_end_model
#print axioms actual_CT01_W_two_arm_posted_seam
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01LiteralRetainedW
