import P026GG28OrdinaryTransitions
import P026OrdinaryGlobalFrameLaws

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


namespace P026GG28RetainedOrdinary
open P026Ordinary P026GG28OrdinaryPair P026GG28RetainedGlobal
open P026GG28OrdinaryTransitions GG28Construction

structure FixedArrow (hn : 0 < n) (β : ℝ) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p) (q : capAttachmentOriginalPiece x d S.completion)
    (b : (retained949RegularChart x d n S q).domain) where
  base : OpenPartialHomeomorph E4 E4
  smooth : ContDiffOn ℝ ∞ base base.source
  source : base.source ⊆ (retained809NormalizedChart x d n S hn β p a).domain
  target : base.target ⊆ (retained809OrdinaryNormalizedChart x d n S β q b).domain
  projection : ∀ u ∈ base.source,
    (retained809OrdinaryNormalizedChart x d n S β q b).projection (base u) =
      (retained809NormalizedChart x d n S hn β p a).projection u

namespace FixedArrow
variable {x d n S} {hn : 0 < n} {β : ℝ} {p : Completion.Surface d.disk}
  {a : retained949Domain x d n S p} {q : capAttachmentOriginalPiece x d S.completion}
  {b : (retained949RegularChart x d n S q).domain}

abbrev sourceGauge (_A : FixedArrow x d n S hn β p a q b) : E4 ≃L[ℝ] E4 :=
  retained950NativeGauge (retained984Weight x d n S p a.val)

def sourcePoint (A : FixedArrow x d n S hn β p a q b) (u : E4)
    (hu : u ∈ A.base.source) : OffAxisSource n (S.atlas.charts p).chart :=
  retainedOrdinarySource x d n S hn β p a q b u (A.base u)
    (A.source hu) (A.target (A.base.map_source hu)) (A.projection u hu).symm

theorem sourcePoint_value (A : FixedArrow x d n S hn β p a q b) (u : E4)
    (hu : u ∈ A.base.source) : (A.sourcePoint u hu).val = A.sourceGauge.symm u := rfl

theorem point_eq (A : FixedArrow x d n S hn β p a q b) (u : E4)
    (hu : u ∈ A.base.source) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    coverPoint n (S.atlas.charts p).chart (A.sourcePoint u hu) =
      ordinaryPoint x d S q b (A.base u) :=
  retainedOrdinaryPoint_eq x d n S hn β p a q b u (A.base u)
    (A.source hu) (A.target (A.base.map_source hu)) (A.projection u hu).symm

def transition (A : FixedArrow x d n S hn β p a q b) (u : E4) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  (actualRetainedFrame S.bundle (S.atlas.charts p) (A.sourceGauge.symm u)).symm

theorem transition_smooth (A : FixedArrow x d n S hn β p a q b) :
    ContDiffOn ℝ ∞ (fun u => (A.transition u).toContinuousLinearEquiv.toContinuousLinearMap)
      A.base.source :=
  (actualRetainedFrame_inverse_smooth S.bundle (S.atlas.charts p) S.adjoint).comp
    A.sourceGauge.symm.contDiff.contDiffOn (fun u hu => (A.sourcePoint u hu).property)

theorem transition_inverse_smooth (A : FixedArrow x d n S hn β p a q b) :
    ContDiffOn ℝ ∞ (fun u => (A.transition u).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      A.base.source :=
  (actualRetainedFrame_smooth S.bundle (S.atlas.charts p) S.adjoint).comp
    A.sourceGauge.symm.contDiff.contDiffOn (fun u hu => (A.sourcePoint u hu).property)

theorem transition_bracket (A : FixedArrow x d n S hn β p a q b)
    (u : E4) (v w : AdjointModel) : A.transition u (nativeBracket v w) =
      nativeBracket (A.transition u v) (A.transition u w) :=
  actualRetainedFrame_inverse_bracket S.bundle (S.atlas.charts p) (A.sourceGauge.symm u) v w

theorem transition_orientation (A : FixedArrow x d n S hn β p a q b)
    (u : E4) (v : Fin 3 → AdjointModel) :
    nativeOrientation (fun i => A.transition u (v i)) = nativeOrientation v :=
  actualRetainedFrame_inverse_orientation S.bundle (S.atlas.charts p) (A.sourceGauge.symm u) v

theorem transition_actual (A : FixedArrow x d n S hn β p a q b)
    (u : E4) (hu : u ∈ A.base.source) (v : AdjointModel) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    equalityIsometry (Fiber S.bundle) (A.point_eq u hu)
      (((S.atlas.charts p).fiberIsometry (A.sourcePoint u hu)).symm v) =
    actualOrdinaryAdjointFrame x d S β q b (A.base u)
      (A.target (A.base.map_source hu)) (A.transition u v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  rw [actualOrdinaryAdjointFrame_eq]
  have hr := actualRetainedFrame_inverse_read S.bundle (S.atlas.charts p) (A.sourcePoint u hu) v
  change actualOriginalFrame S.bundle (coverPoint n (S.atlas.charts p).chart (A.sourcePoint u hu))
    (A.transition u v) = _ at hr
  rw [← hr]
  exact actualOriginalFrame_transport x d n S (A.point_eq u hu) (A.transition u v)

end FixedArrow
end P026GG28RetainedOrdinary
end KnotHolonomy.ContractRevision20261117.SourceForward0306
