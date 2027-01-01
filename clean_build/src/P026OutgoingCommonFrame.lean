import P026FullOriginalRead
import P026OutgoingGlobalOperator
import P026MixedOutgoingReadback
import P026MixedOutgoingOrdinaryIncidence

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026OutgoingCommonFrame
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG02 Window812
open GG02.G5R812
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
attribute [local reducible] axisBox fullDisk punctBox axisPlane
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open GC03
open SourceActualIncomingBallNative001
open GG02.Reentry994 GG02.Reentry992 GG02.Reentry993 GG02.Reentry983 GG02.Reentry990
open GG06.Rescue809 GG02.OriginalFrame809 GG02.OriginalBeta809 GG02.Reentry984
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open GG02.Reentry996 GG02.Reentry993
open GG02.Reentry999 GG02.Reentry997
open GG02.Reentry995 GG02.G5R812
open GG02.Reentry1000

open GG02.Reentry1002 GG02.Reentry1007 GG02.Outgoing809 GG02.OriginalWeight809
open GG02.Reentry1008 GG02.Reentry995 P012Original

open P026Ordinary GG06.Reentry981 GG02.Reentry1012 Filter


open P026FullOriginalRead P026MixedOutgoingRegular Geometry.GG26CanonicalFibre
open P026GG28CapGlobalOutgoing P026Ordinary

variable (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle)

/-- The common outgoing model frame is the inverse of the literal GG24
physical frame in the one original global frame.  The actual regular seam
is uniquely determined by its cap component. -/
def frame (hn : 0 < n) (q : actual962FullPiece x d n) (u : E4) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel := by
  classical
  exact if h : ∃ b : regularInterior x d n,
      b.val.val.2 = physicalLift x d n S hn q u then
    (P026OutgoingGlobal.isometry x d S hS hAb anchor
      (actualGG24FromRegularSeam x d n S.completion (Classical.choose h))).symm
  else LinearIsometryEquiv.refl ℝ _

theorem frame_read (hn : 0 < n) (q : actual962FullPiece x d n) (u : E4)
    (b : regularInterior x d n)
    (hb : b.val.val.2 = physicalLift x d n S hn q u) :
    frame x d n S hS hAb anchor hn q u =
      (P026OutgoingGlobal.isometry x d S hS hAb anchor
        (actualGG24FromRegularSeam x d n S.completion b)).symm := by
  classical
  have h : ∃ b : regularInterior x d n,
      b.val.val.2 = physicalLift x d n S hn q u := ⟨b,hb⟩
  have he : Classical.choose h = b := Subtype.ext
    (outgoing779_original_cap_component_injective x d n
      ((Classical.choose_spec h).trans hb.symm))
  simp only [frame, dite_eq_left h, he]

/-- Original incidence in the unchanged gluing constructs the actual
regular outgoing seam, with the exact original complement point. -/
theorem original_lift_regular_seam (hn : 0 < n) (q : actual962FullPiece x d n)
    (u : E4) (hu : u ∈ (outgoing809NormalizedChart x d n S hn q).domain)
    (p : Complement S.completion)
    (hp : OriginalLift x d n S ((outgoing809NormalizedChart x d n S hn q).projection u) p) :
    ∃ b : regularInterior x d n,
      b.val.val.2 = physicalLift x d n S hn q u ∧
      (actualGG24FromRegularSeam x d n S.completion b).val.2.val = p := by
  obtain ⟨a, ha, hπ⟩ := hp
  let gb := gauge x d n S hn q
  let v := physicalLift x d n S hn q u
  have hd : gb.symm u ∈ (actual966ChartAt x d n S hn q).domain := hu.1
  have source := actual950_family_domain x d n S hn q (gb.symm u) hd
  let c : capAttachmentBall x d := ⟨(capBranchedProjection x d n v).val, source.2⟩
  have cap : (outgoing809NormalizedChart x d n S hn q).projection u =
      Geometry.GP942.Rescue809.outgoingInclusion x d S.completion c := by
    change (actual966ChartAt x d n S hn q).projection (gb.symm u) = _
    rw [actual950_family_projection]
    change Geometry.GP942.Rescue809.outgoingInclusion x d S.completion
      (actual962PiecePoint x d n q v) = _
    apply congrArg _
    exact Subtype.ext (actual962_piece_point_val x d n q source.2)
  have crossing : Geometry.GP942.Rescue809.outgoingInclusion x d S.completion c =
      rightInclusion (actualTwoCapOverlap x d S.completion) a := cap.symm.trans hπ.symm
  obtain ⟨b, hc, hb, _lo, _hi⟩ :=
    actual950_outgoing_cross_parameter x d S.completion c a crossing
  have cv : (capBranchedProjection x d n v).val = (capAttachmentCapPoint x d b).val :=
    congrArg Subtype.val hc
  have ov : p.val = originalCollarAmbient x d S.completion true b :=
    ha.symm.trans (congrArg Subtype.val hb)
  let t : ActualOutgoingFilledSeam x d n := ⟨(b,v),cv⟩
  have reg : b.1 ∉ range d.representative := by
    intro knot
    have branch : t.val.2 ∈ range (capBranchInclusion x d n) :=
      (capBranchedProjection_divisor_iff x d n _).mp (by
        rw [t.property]
        exact (collarKnot_divisor x d _).mpr knot)
    have old := (actualOutgoingFilledOriginal_axis_iff x d S.completion n t).mpr branch
    change originalCollarAmbient x d S.completion true b ∈ range (Completion.surfaceMap d.disk) at old
    rw [← ov] at old
    exact p.property old
  refine ⟨⟨t,reg⟩,rfl,?_⟩
  apply Subtype.ext
  exact ov.symm

theorem originalFrame_transport {p q : Complement S.completion} (e : p = q)
    (T : AdjointModel) :
    e ▸ actualOriginalFrame S.bundle p T = actualOriginalFrame S.bundle q T := by
  subst q
  rfl

section Retained
open P026MixedOutgoingData P026MixedOutgoingGlue P026MixedOutgoingReadback
variable {x d n S} [NeZero n] {hn : 0 < n} {β : ℝ} {p : Completion.Surface d.disk}
  {bp : retained949Domain x d n S p} {q : actual962FullPiece x d n}
  (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D5 : GG05Data x d n S hn g β)
  (hPositive : PositiveNormalConvention S) (D20 : GG20Data x d S anchor)
  (A : P026MixedOutgoingData.FixedArrow x d n S hn β p bp q)

theorem retained_inverse_global (u : E4) (hu : u ∈ A.base.source)
    (hr : u ∈ A.regularSet) (r : A.RegularPair u) (v : V S hS hAb anchor) :
    (transition g D5 hS hAb hPositive anchor D20 A u).symm v =
      actualRetainedFrame S.bundle (S.atlas.charts p) (A.gauge.symm u)
        (P026OutgoingGlobal.isometry x d S hS hAb anchor
          (actualGG24FromRegularSeam x d n S.completion r.seam)
          ((initialFrame S hS hAb anchor).symm v)) := by
  have hp := P026OutgoingGlobal.physical_read x d S hS hAb anchor
    (actualGG24FromRegularSeam x d n S.completion r.seam)
    ((initialFrame S hS hAb anchor).symm v)
  rw [LinearIsometryEquiv.apply_symm_apply] at hp
  change actualOriginalFrame S.bundle
    (actualGG24FromRegularSeam x d n S.completion r.seam).val.2.val
    (P026OutgoingGlobal.isometry x d S hS hAb anchor
      (actualGG24FromRegularSeam x d n S.completion r.seam)
      ((initialFrame S hS hAb anchor).symm v)) =
      regularFrame x d n S hS hAb anchor r.seam v at hp
  rw [transition_inverse_physical_cast g D5 hS hAb hPositive anchor D20 A u hu hr r v,
    ← hp, originalFrame_transport x d n S r.base_eq,
    ← actualRetainedFrame_read S.bundle (S.atlas.charts p) r.source,
    r.source_value]

/-- Exact retained-to-outgoing common-frame factor, using the unchanged
original retained frame and the genuine GG24 physical outgoing frame. -/
theorem retained_transition_frame (u : E4) (hu : u ∈ A.base.source)
    (hr : u ∈ A.regularSet) (T : AdjointModel) :
    (initialFrame S hS hAb anchor).symm
      (transition g D5 hS hAb hPositive anchor D20 A u
        (actualRetainedFrame S.bundle (S.atlas.charts p) (A.gauge.symm u) T)) =
      frame x d n S hS hAb anchor hn q (A.base u) T := by
  let r := A.regularPair u hu hr
  rw [frame_read x d n S hS hAb anchor hn q (A.base u) r.seam r.target_value]
  apply (P026OutgoingGlobal.isometry x d S hS hAb anchor
    (actualGG24FromRegularSeam x d n S.completion r.seam)).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  have h := retained_inverse_global hS hAb anchor g D5 hPositive D20 A u hu hr r
    (transition g D5 hS hAb hPositive anchor D20 A u
      (actualRetainedFrame S.bundle (S.atlas.charts p) (A.gauge.symm u) T))
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact ((actualRetainedFrame S.bundle (S.atlas.charts p) (A.gauge.symm u)).injective h).symm
end Retained

#print axioms frame_read
#print axioms original_lift_regular_seam
#print axioms retained_transition_frame
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026OutgoingCommonFrame
