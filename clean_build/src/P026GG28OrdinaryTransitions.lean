import P026GG28RetainedGlobal
import P026GG28OrdinaryPair
import P026OrdinaryGlobalFrame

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


namespace P026GG28OrdinaryTransitions
open P026Ordinary P026GG28OrdinaryPair P026GG28RetainedGlobal Filter

theorem actualOrdinaryAdjointFrame_eq (β : ℝ)
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain) (z : E4)
    (hz : z ∈ ordinarySource x d S β q a) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    actualOrdinaryAdjointFrame x d S β q a z hz =
      actualOriginalFrame S.bundle (ordinaryPoint x d S q a z) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  rfl

theorem actualOriginalFrame_transport {s t : Complement S.completion} (h : s = t)
    (v : AdjointModel) :
    equalityIsometry (Fiber S.bundle) h (actualOriginalFrame S.bundle s v) =
      actualOriginalFrame S.bundle t v := by
  cases h
  rfl

structure FixedArrow (β : ℝ) (q r : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain)
    (b : (retained949RegularChart x d n S r).domain) where
  base : OpenPartialHomeomorph E4 E4
  smooth : ContDiffOn ℝ ∞ base base.source
  source : base.source ⊆ (retained809OrdinaryNormalizedChart x d n S β q a).domain
  target : base.target ⊆ (retained809OrdinaryNormalizedChart x d n S β r b).domain
  projection : ∀ u ∈ base.source,
    (retained809OrdinaryNormalizedChart x d n S β r b).projection (base u) =
      (retained809OrdinaryNormalizedChart x d n S β q a).projection u

namespace FixedArrow
variable {x d n S} {β : ℝ} {q r : capAttachmentOriginalPiece x d S.completion}
  {a : (retained949RegularChart x d n S q).domain}
  {b : (retained949RegularChart x d n S r).domain}

def transition (_A : FixedArrow x d n S β q r a b) (_u : E4) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel := LinearIsometryEquiv.refl ℝ _

theorem point_eq (A : FixedArrow x d n S β q r a b)
    (u : E4) (hu : u ∈ A.base.source) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    ordinaryPoint x d S q a u = ordinaryPoint x d S r b (A.base u) :=
  ordinaryPoint_eq x d n S β q r a b u (A.base u)
    (A.source hu) (A.target (A.base.map_source hu)) (A.projection u hu).symm

theorem transition_actual (A : FixedArrow x d n S β q r a b)
    (u : E4) (hu : u ∈ A.base.source) (v : AdjointModel) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    equalityIsometry (Fiber S.bundle) (A.point_eq u hu)
      (actualOrdinaryAdjointFrame x d S β q a u (A.source hu) v) =
    actualOrdinaryAdjointFrame x d S β r b (A.base u)
      (A.target (A.base.map_source hu)) (A.transition u v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  rw [actualOrdinaryAdjointFrame_eq, actualOrdinaryAdjointFrame_eq]
  exact actualOriginalFrame_transport x d n S (A.point_eq u hu) v

theorem transition_smooth (A : FixedArrow x d n S β q r a b) :
    ContDiff ℝ ∞ (fun u => (A.transition u).toContinuousLinearEquiv.toContinuousLinearMap) := by
  exact (contDiff_const : ContDiff ℝ ∞ (fun _ : E4 =>
    (LinearIsometryEquiv.refl ℝ AdjointModel).toContinuousLinearEquiv.toContinuousLinearMap))

theorem transition_derivative (A : FixedArrow x d n S β q r a b) (u v : E4) :
    fderiv ℝ (fun z => (A.transition z).toContinuousLinearEquiv.toContinuousLinearMap) u v = 0 := by
  simp [transition]

theorem point_derivative (A : FixedArrow x d n S β q r a b)
    (u : E4) (hu : u ∈ A.base.source) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) u =
      (mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S r b) (A.base u)).comp
        (fderiv ℝ A.base u) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  have heq : (ordinaryPoint x d S r b ∘ A.base) =ᶠ[𝓝 u] ordinaryPoint x d S q a := by
    filter_upwards [A.base.open_source.mem_nhds hu] with z hz
    exact (A.point_eq z hz).symm
  have hd := heq.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  change mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S r b ∘ A.base) u =
    mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) u at hd
  rw [mfderiv_comp u
    ((ordinaryPoint_contMDiffAt x d S β r b (A.base u)
      (A.target (A.base.map_source hu))).mdifferentiableAt (by simp))
    (((A.smooth u hu).contDiffAt (A.base.open_source.mem_nhds hu)).contMDiffAt.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv] at hd
  exact hd.symm

theorem coefficients_transform (A : FixedArrow x d n S β q r a b)
    (u : E4) (hu : u ∈ A.base.source) (v : E4) (T : AdjointModel) :
    actualOrdinaryCoefficients x d S β r b ⟨A.base u,A.target (A.base.map_source hu)⟩
      (fderiv ℝ A.base u v) T =
    actualOrdinaryCoefficients x d S β q a ⟨u,A.source hu⟩ v T := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  rw [actualOrdinaryCoefficients_original_read, actualOrdinaryCoefficients_original_read,
    actualOrdinaryAdjointFrame_eq, actualOrdinaryAdjointFrame_eq]
  rw [A.point_derivative u hu]
  change _ = (actualOriginalFrame S.bundle (ordinaryPoint x d S q a u)).symm
    (S.nativeAdjoint.val _ (ordinaryPoint x d S q a u)
      (mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S r b) (A.base u) (fderiv ℝ A.base u v)))
  rw [A.point_eq u hu]

end FixedArrow
end P026GG28OrdinaryTransitions
end KnotHolonomy.ContractRevision20261117.SourceForward0306
