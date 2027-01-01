import CT01AmbientSmallSignedClock
import CT01PostedSourceRetainedSDR
import CT01PostedSourceCapsSDR
import CT01SameClockSignedSourceSeams
import CT01A4LiteralSourceSDR
import CT01LiteralRetainedW
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology Manifold DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceActualCapSphereCollar
open KnotHolonomy.Geometry.SeifertRadialPushIn (ballDefiner ballDefiner_contDiff)
open CT01CurrentOutwardFirstAmbientSigns
open scoped ContDiff Manifold InnerProductSpace
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentActualAmbientOpenCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralQuotientCompactSeam
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentFixedClockSeamHomeomorph
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralAmbientOverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientOverlapProjectionV4
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientOverlapInclusionsV4
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientCapsOpenSDRV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientRetainedOpenSDR
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentIncomingSuppliedClockCore
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutgoingNativeRetraction
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientOverlapSDRInclusionSquaresV5
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentOutwardSignedGeometryAtOneWitness
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "Ov" => actualTwoCapOverlap x d G
local notation "X" => ActualTwoCapAttachment x d G


open SourceActualCapIntrinsicCollar SourceActualSeifertCap SourceActualIncomingAttachment001
open KnotHolonomy.Unknotting.KnotType
open GP031050 GP031056 GP031058
open SourceOriginalSurfaceSeamOrientation SourceOriginalSurfaceCollarFrame
open KnotHolonomy.Dots.Development.FlatCorrespondence
open CT01AmbientSmallSignedClock CT01PostedSourceRetainedSDR CT01PostedSourceCapsSDR
open CT01A4LiteralSourceSDR CT01OriginalRetainedSignedSuppliers
open CT01CurrentSurfaceCompactCoverPullback
open CT01CurrentLiteralSourceCircleHomeomorph CT01SameClockSignedSourceSeams
open Geometry.GP03.OriginalEulerCover Geometry.GP03.FullActualSourceOverlapSDR
local notation "Y" => OriginalSigma x d G
local notation "InSrc" => ct01ActualIncoming x d G
local notation "OutSrc" => ct01ActualOutgoing x d G
local notation "RetSrc" => ct01ActualRetained x d G
local notation "CapSrc" => InSrc ∪ OutSrc
local notation "Clock" => capAttachmentTimeOpen x d
local notation "S" => (UnitS3 ⊕ UnitS3)
local notation "CoreMeet" => (fun t : Clock => (range (ct01CompactBothCapsInsertion x d G t) ∩
  range (ct01CompactRetainedInsertion x d G t)))


local notation "Caps" => ambientCapsOpen x d G
local notation "Ret" => ambientRetainedOpen x d G



open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientOverlapAffineSDRV4

/-- Exact closed ambient open covers and literal signed sphere seam at one clock. -/
def CT01AmbientAt (t : Clock) : Prop :=
      (IsOpen Ret ∧ IsOpen Caps ∧ Ret ∪ Caps = univ) ∧
      CT01AmbientOutwardSignsAt x d G t ∧
      (letI := actualAmbientTopology x d G
       StrongCore (ct01CurrentCapsOpenCoreInclusion x d G t) ∧
       StrongCore (ct01CurrentRetainedOpenCoreInclusion x d G t) ∧
       StrongCore (ct01CurrentAmbientCompactSeamIntoOverlap x d G t)) ∧
      (∀ s : S,
        let p := ct01_actual_compact_seam_homeomorph x d G t s
        let q : actualTwoCapParameters x d :=
          Sum.map (fun θ => (θ,t)) (fun θ => (θ,t)) s
        (ct01CurrentAmbientCompactSeamToCaps x d G t p).val =
          leftInclusion Ov (actualTwoCapPoint x d q) ∧
        (ct01CurrentAmbientCompactSeamToRetained x d G t p).val =
          rightInclusion Ov (actualTwoCapOriginalPoint x d G q))

/-- Exact actual raw original source frames at the same chosen physical time. -/
def CT01SourceSignsAt (t : Clock) : Prop :=
  (∀ a : ℝ,
    letI := G.surfaceCharts
    let p : ℝ × Clock := (a,t)
    let i := incomingRetainedAngleParam x d G
    let o := fun v : ℝ × Clock => originalOutgoingSurfaceAngleEnd d.disk (v.1,capAttachmentShift x d v.2)
    let fin : (ℝ×ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
      (G.surfaceOrientation.topForm (i p)).compContinuousLinearMap
        (mfderiv SurfaceAngleTimeModel (𝓡 2) i p)
    let fout : (ℝ×ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
      (G.surfaceOrientation.topForm (o p)).compContinuousLinearMap
        (mfderiv SurfaceAngleTimeModel (𝓡 2) o p)
    fin ct01SourceRawRetainedOutward < 0 ∧ 0 < fout ct01SourceRawRetainedOutward ∧
      0 < fin ct01SourceRawCapOutward ∧ fout ct01SourceRawCapOutward < 0) ∧
  (∀ a : ℝ,
    (actual_CT01_incoming_sigma_intersection x d G (Circle.exp a,t)).val.val =
      rightInclusion Ov (incomingAttachmentOriginalPoint x d G (unknotRepresentative (Circle.exp a),t)) ∧
    (actual_CT01_outgoing_sigma_intersection x d G (Circle.exp a,t)).val.val =
      rightInclusion Ov (capAttachmentOriginalPoint x d G (d.representative (Circle.exp a),t)))

/-- Original source open cover and strong compact-piece and overlap retractions.
The compact inclusions are the actual posted subtype inclusions, not arbitrary
homotopy equivalences. Both overlap circles post the exact original cap seam. -/
def CT01SourceAt (t : Clock) : Prop :=
  (IsOpen RetSrc ∧ IsOpen CapSrc ∧ RetSrc ∪ CapSrc = univ) ∧
  (IsCompact (ct01SourceRetainedCompact x d G t) ∧ IsCompact (ct01SourceCapsCompact x d G t) ∧
    ct01SourceCapsCompact x d G t ∪ ct01SourceRetainedCompact x d G t = univ) ∧
  StrongCore (actual_source_posted_retained_core_inclusion x d G t) ∧
  StrongCore (actual_source_posted_caps_core_inclusion x d G t) ∧
  sourceLabelSliceRetraction x d (literalActualSourceOverlapClockHomeomorph x d G) t ∧
  (∀ a : Circle ⊕ Circle,
    (literalActualSourceOverlapClockHomeomorph x d G (a,t)).val =
      (ct01_current_literal_source_circle_homeomorph x d G t a).val) ∧
  CT01SourceSignsAt x d G t

/-- The original uncollared ambient W is not identified with the extended
cut core. Its canonical map factors through the actual compact clock core, and
the actual open retained piece strongly retracts onto original W. -/
def CT01OriginalWAt (t : Clock) : Prop :=
  letI := actualAmbientTopology x d G
  StrongCore (CT01LiteralRetainedW.actual_CT01_retained_W_inclusion x d G) ∧
  (∀ w : GlobalBlowup d.disk,
    ct01CurrentRetainedOpenCoreInclusion x d G t
      ⟨Completion.ambientCore d.disk w,by
        change (0:ℝ) ≤ 2+t.val
        linarith [t.property.1]⟩ =
      CT01LiteralRetainedW.actual_CT01_retained_W_inclusion x d G w) ∧
  ∀ θ : UnitS3,
    CT01LiteralRetainedW.actual_CT01_retained_W_collapse x d G
      (ct01CurrentRetainedOpenChart x d G (actualTwoCapOriginalPoint x d G (.inl (θ,t)))) =
        (outerBoundary d.disk θ).val ∧
    CT01LiteralRetainedW.actual_CT01_retained_W_collapse x d G
      (ct01CurrentRetainedOpenChart x d G (actualTwoCapOriginalPoint x d G (.inr (θ,t)))) =
        (innerBoundary d.disk θ).val

/-- The source uncollared original A, with its literal supported inclusion,
not the different compact collared source core. -/
def CT01OriginalAAt (t : Clock) : Prop :=
  StrongCore (originalAIntoRetainedOpen x d G) ∧
  (actual_source_posted_retained_core_inclusion x d G t).comp
    (originalAIntoSameCompactCut x d G t) = originalAIntoRetainedOpen x d G ∧
  ∀ p : PuncturedSource d.disk, (originalAIntoRetainedOpen x d G p).val =
    retainedInDivisor x d G (exactCT08CoreLift x d G p)

/-- The original proper transform on the uncollared A4 types commutes
literally with the included original ambient and source cores. -/
def CT01OriginalProperTransformSquare : Prop :=
  letI := actualAmbientTopology x d G
  ∀ p : PuncturedSource d.disk,
    (originalAIntoRetainedOpen x d G p).val.val =
      (CT01LiteralRetainedW.actual_CT01_retained_W_inclusion x d G
        (globalProperTransform d.disk p)).val

theorem actual_CT01_original_proper_transform_square :
    CT01OriginalProperTransformSquare x d G := by
  let := actualAmbientTopology x d G
  intro p
  rfl

/-- The original ambient and signed source CT01 payload with exactly one
selected physical clock. Its light extra bound is also the original CT08
outgoing trim admissibility condition. -/
structure CT01Data where
  clock : Clock
  clock_lt_intrinsic : clock.val < capCollarWidth x d
  clock_lt_one : clock.val < 1
  outgoing_physical_ball :
    outgoingCappedCore x d clock.val = closedBall (0:E4) (Real.sqrt (1-clock.val))
  ambient : CT01AmbientAt x d G clock
  source : CT01SourceAt x d G clock
  originalW : CT01OriginalWAt x d G clock
  originalA : CT01OriginalAAt x d G clock
  originalTransform : CT01OriginalProperTransformSquare x d G

theorem actual_CT01SourceAt (t : Clock) (ht : t.val < capCollarWidth x d) :
    CT01SourceAt x d G t := by
  obtain ⟨hR,hI,hO,_,cover⟩ := ct01_actual_sigma_open_cover x d G
  obtain ⟨ov,posts⟩ := actual_CT01_full_source_overlap_strong_retraction x d G t
  refine ⟨⟨hR,hI.union hO,cover⟩,ct01_actual_source_compact_cover_pullback x d G t,
    actual_CT01_posted_source_retained_strong_retraction x d G t,
    actual_CT01_posted_source_caps_strong_retraction x d G t ht,ov,posts,?_,?_⟩
  · intro a
    exact actual_CT01_sameClock_source_outward_signs x d G (a,t)
  · intro a
    exact (actual_CT01_sameClock_signBases_commute x d G a t).2.2

/-- No later consumer reselects the clock or chooses independent cut times. -/
def actual_CT01Data : CT01Data x d G := by
  have witness : ∃ t : Clock, t.val < capCollarWidth x d ∧ t.val < 1 ∧
      outgoingCappedCore x d t.val = closedBall (0:E4) (Real.sqrt (1-t.val)) ∧ CT01AmbientAt x d G t :=
    actual_ambient_open_cover_at_signed_clock_below x d G (capCollarWidth x d) (capCollarWidth_pos x d)
  let t := Classical.choose witness
  have spec := Classical.choose_spec witness
  have hw : CT01OriginalWAt x d G t :=
    ⟨CT01LiteralRetainedW.actual_CT01_retained_W_strong x d G,
      CT01LiteralRetainedW.actual_CT01_W_through_clock_core x d G t,
      CT01LiteralRetainedW.actual_CT01_W_two_arm_posted_seam x d G t⟩
  have ha : CT01OriginalAAt x d G t :=
    ⟨actual_source_retained_strong_retracts_to_original_A x d G,
      original_A_same_cut_literal_inclusion_square x d G t⟩
  exact ⟨t,spec.1,spec.2.1,spec.2.2.1,spec.2.2.2,actual_CT01SourceAt x d G t spec.1,hw,ha,actual_CT01_original_proper_transform_square x d G⟩

#print axioms actual_CT01_original_proper_transform_square
#print axioms actual_CT01SourceAt
#print axioms actual_CT01Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306
