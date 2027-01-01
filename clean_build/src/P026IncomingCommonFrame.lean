import P026FullOriginalRead
import P026IncomingGlobalOperator
import P026MixedIncomingPhysicalDeck
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open Geometry.GG02.Reentry996 Geometry.GG13 Geometry.GG17
open KnotHolonomy.ContractRevision20261109 SourceFiniteFourier SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)





set_option maxRecDepth 4096


namespace P026IncomingCommonFrame
open P026FullOriginalRead P026Ordinary Geometry.GG26CanonicalFibre
open SourceActualTwoCapEndFrame SourceActualTwoCapEndFrameSmooth
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open Geometry.GG21PositiveAxisPoint Geometry.GG02.Incoming809
open P026MixedIncomingAxisRead P026GG28MixedPhysical
open ASDCharacteristicNumbers Window812 P012Original
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809

variable (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)

/-- A common incoming model frame relative to the one original global frame
at the coarse base point.  This auxiliary total extension is only used through
its exact readback on regular chart points. -/
def frame (hn : 0 < n) (center : incomingCapBall) (u : E4) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel := by
  classical
  exact if h : incoming863InverseChart center u ∉ incomingCapDivisor then
    (P026IncomingGlobal.isometry x d S hS hAb anchor hR
      (originalPoint x d n S hS hAb anchor
        ((incoming949Chart x d n S hn center).projection u))
      ⟨incoming863InverseChart center u,h⟩).symm
  else LinearIsometryEquiv.refl ℝ _

theorem frame_read (hn : 0 < n) (center : incomingCapBall) (u : E4)
    (q : incomingComplementOpen) (hq : q.val = incoming863InverseChart center u) :
    frame x d n S hS hAb anchor hR hn center u =
      (P026IncomingGlobal.isometry x d S hS hAb anchor hR
        (originalPoint x d n S hS hAb anchor
          ((incoming949Chart x d n S hn center).projection u)) q).symm := by
  have hr : incoming863InverseChart center u ∉ incomingCapDivisor := by
    rw [← hq]
    exact q.property
  have he : (⟨incoming863InverseChart center u,hr⟩ : incomingComplementOpen) = q :=
    Subtype.ext hq.symm
  simp only [frame, dite_eq_left hr, he]

theorem regular_point (hn : 0 < n) (center : incomingCapBall) (u : E4)
    (hu : u ∈ (incoming949Chart x d n S hn center).domain)
    (hr : incomingNormalCoordinate u ≠ 0) :
    incoming863InverseChart center u ∉ incomingCapDivisor := by
  intro h
  have h0 : (incoming863InverseChart center u).val 2 = 0 ∧
      (incoming863InverseChart center u).val 3 = 0 := h
  rw [(incoming949_chart_exact center).2.2 u hu] at h0
  exact hr ((incomingNormalCoordinate_zero_iff u).mpr h0)

theorem originalFrame_transport {p q : Complement S.completion} (e : p = q)
    (T : AdjointModel) :
    e ▸ actualOriginalFrame S.bundle p T = actualOriginalFrame S.bundle q T := by
  subst q
  rfl

section Retained
open P026MixedIncomingData P026MixedIncomingGlue P026MixedIncomingReadback
open P026MixedIncomingPhysical
variable {x d n S} {hn : 0 < n} {β : ℝ} {p : Completion.Surface d.disk}
  {bp : retained949Domain x d n S p} {center : incomingCapBall}
  (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D5 : GG05Data x d n S hn g β)
  (hPositive : PositiveNormalConvention S) (D20 : GG20Data x d S anchor)
  (A : FixedArrow x d n S hn β p bp center)
variable [NeZero n]

omit [NeZero n] in
theorem retained_originalPoint (u : E4) (hu : u ∈ A.base.source)
    (_hr : u ∈ A.regularSet) (r : A.RegularPair u) :
    originalPoint x d n S hS hAb anchor
      ((incoming949Chart x d n S hn center).projection (A.base u)) =
      coverPoint n (S.atlas.charts p).chart r.source := by
  apply originalPoint_eq
  rw [A.projection u hu]
  exact retained_lift x d n S hn β p bp u (A.source hu) r.source r.source_value

theorem retained_inverse_global (u : E4) (hu : u ∈ A.base.source)
    (hr : u ∈ A.regularSet) (r : A.RegularPair u) (v : V S hS hAb anchor) :
    (transition g D5 hS hAb hPositive anchor hR D20 A u).symm v =
      actualRetainedFrame S.bundle (S.atlas.charts p) (A.gauge.symm u)
        (P026IncomingGlobal.isometry x d S hS hAb anchor hR
          (coverPoint n (S.atlas.charts p).chart r.source) (A.capPoint u hu hr)
          ((initialFrame S hS hAb anchor).symm v)) := by
  let R := p012IncomingRegularParameter x d n r.seam r.regular
  have hq : SourceActualIncomingRadialProjection001.incomingAttachmentComplementPoint x d R =
      A.capPoint u hu hr :=
    (p012IncomingRegularParameter_cap x d r.seam r.regular).trans (A.regularPair_cap u hu hr r)
  have he : Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion R =
      coverPoint n (S.atlas.charts p).chart r.source := r.base_eq
  have h := transition_inverse_physical g D5 hS hAb hPositive anchor hR D20 A u hu hr r v
  have hp := P026IncomingGlobal.physical_read x d S hS hAb anchor hR R
    ((initialFrame S hS hAb anchor).symm v)
  change actualOriginalFrame S.bundle
      (Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion R)
      (P026IncomingGlobal.isometry x d S hS hAb anchor hR
        (Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion R)
        (SourceActualIncomingRadialProjection001.incomingAttachmentComplementPoint x d R)
        ((initialFrame S hS hAb anchor).symm v)) =
      physicalFrame x d S hS hAb anchor hR R v at hp
  rw [← hp] at h
  rw [originalFrame_transport x d n S he] at h
  rw [he, hq] at h
  rw [← actualRetainedFrame_read S.bundle (S.atlas.charts p) r.source] at h
  rw [r.source_value] at h
  exact h

/-- The literal retained-to-incoming fibre map sends the established noncap
common frame to the incoming common frame. -/
theorem retained_transition_frame (u : E4) (hu : u ∈ A.base.source)
    (hr : u ∈ A.regularSet) (T : AdjointModel) :
    (initialFrame S hS hAb anchor).symm
      (transition g D5 hS hAb hPositive anchor hR D20 A u
        (actualRetainedFrame S.bundle (S.atlas.charts p) (A.gauge.symm u) T)) =
      frame x d n S hS hAb anchor hR hn center (A.base u) T := by
  let r := A.regularPair u hu hr
  rw [frame_read x d n S hS hAb anchor hR hn center (A.base u)
    (A.capPoint u hu hr) rfl, retained_originalPoint hS hAb anchor A u hu hr r]
  apply (P026IncomingGlobal.isometry x d S hS hAb anchor hR
    (coverPoint n (S.atlas.charts p).chart r.source) (A.capPoint u hu hr)).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  have h := retained_inverse_global hS hAb anchor hR g D5 hPositive D20 A u hu hr r
    (transition g D5 hS hAb hPositive anchor hR D20 A u
      (actualRetainedFrame S.bundle (S.atlas.charts p) (A.gauge.symm u) T))
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact ((actualRetainedFrame S.bundle (S.atlas.charts p) (A.gauge.symm u)).injective h).symm
end Retained

section Cap
variable [NeZero n]
variable (hPositive : PositiveNormalConvention S) (D20 : GG20Data x d S anchor)

/-- The actual incoming gauge intertwines the original signed GG26 action.
The point in the global frame is arbitrary but identical on both sides. -/
theorem isometry_action (p : Complement S.completion) (q : incomingComplementOpen)
    (k : ZMod n) (v : V S hS hAb anchor) :
    P026IncomingGlobal.isometry x d S hS hAb anchor hR p
      (actualIncomingNativeCapRotation (deckCircle n (k.val : ℤ)) q)
      ((initialFrame S hS hAb anchor).symm
        (Additive.toMul ((GG26Data.ofActual x d S hS hAb hPositive anchor D20).action k) v)) =
    P026IncomingGlobal.isometry x d S hS hAb anchor hR p q
      ((initialFrame S hS hAb anchor).symm v) := by
  have ha := incoming_reads_actual_GG26_action x d S hS hAb hPositive anchor D20 hR
    (positiveAxisSurface (d:=d.disk) anchor) (k.val : ℤ) q v
  have ha' : (initialFrame S hS hAb anchor).symm
      (Additive.toMul ((GG26Data.ofActual x d S hS hAb hPositive anchor D20).action k) v) =
      (S.atlas.charts (positiveAxisSurface (d:=d.disk) anchor)).isotropy (k.val : ℤ)
        ((initialFrame S hS hAb anchor).symm v) := by simpa using ha
  simp only [P026IncomingGlobal.isometry_apply]
  rw [ha', actualIncomingNativeCapGauge_original_isotropy S hS anchor hAb hR hPositive
    (positiveAxisSurface (d:=d.disk) anchor)]

include hPositive D20 in
theorem isometry_model_action (p : Complement S.completion) (q : incomingComplementOpen)
    (k : ZMod n) (v : AdjointModel) :
    P026IncomingGlobal.isometry x d S hS hAb anchor hR p
      (actualIncomingNativeCapRotation (deckCircle n (k.val : ℤ)) q)
      (GG26.originalFiniteIsometry S.bundle
        (S.atlas.charts (positiveAxisSurface (d:=d.disk) anchor)) k v) =
    P026IncomingGlobal.isometry x d S hS hAb anchor hR p q v := by
  have h := isometry_action x d n S hS hAb anchor hR hPositive D20 p q k
    (initialFrame S hS hAb anchor v)
  rw [(GG26Data.ofActual x d S hS hAb hPositive anchor D20).read,
    LinearIsometryEquiv.symm_apply_apply] at h
  exact h

end Cap
#print axioms retained_transition_frame
#print axioms isometry_model_action
end P026IncomingCommonFrame
end KnotHolonomy.ContractRevision20261117.SourceForward0306
