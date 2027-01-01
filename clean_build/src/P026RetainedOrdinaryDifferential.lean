import P026GG28RetainedOrdinary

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


namespace P026RetainedOrdinaryDifferential
open P026Ordinary P026GG28RetainedOrdinary P026GG28RetainedOrdinary.FixedArrow Filter
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldBaseDifferential

variable {x d n S} {hn : 0 < n} {β : ℝ} {p : Completion.Surface d.disk}
  {a : retained949Domain x d n S p} {q : capAttachmentOriginalPiece x d S.completion}
  {b : (retained949RegularChart x d n S q).domain}

theorem true_point_derivative (A : FixedArrow x d n S hn β p a q b)
    (u : E4) (hu : u ∈ A.base.source) (v : E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q b) (A.base u)
      (fderiv ℝ A.base u v) =
      coverTangent n (S.atlas.charts p).chart (A.sourcePoint u hu) (A.sourceGauge.symm v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let c := coverPoint n (S.atlas.charts p).chart (A.sourcePoint u hu)
  let Q := coverBaseExtension S.bundle (S.atlas.charts p) c
  have heq : (ordinaryPoint x d S q b ∘ A.base) =ᶠ[𝓝 u] (Q ∘ A.sourceGauge.symm) := by
    filter_upwards [A.base.open_source.mem_nhds hu] with z hz
    change ordinaryPoint x d S q b (A.base z) = Q (A.sourceGauge.symm z)
    have hr := coverBaseExtension_apply S.bundle (S.atlas.charts p) c (A.sourcePoint z hz)
    exact (A.point_eq z hz).symm.trans hr.symm
  have hd := heq.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  change mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q b ∘ A.base) u =
    mfderiv (𝓡 4) (𝓡 4) (Q ∘ A.sourceGauge.symm) u at hd
  have hp := (ordinaryPoint_contMDiffAt x d S β q b (A.base u)
    (A.target (A.base.map_source hu))).mdifferentiableAt (by simp)
  have ha := ((A.smooth u hu).contDiffAt (A.base.open_source.mem_nhds hu)).contMDiffAt.mdifferentiableAt (by simp)
  have hQ := (coverBaseExtension_contMDiffAt S.bundle (S.atlas.charts p) c
    (A.sourcePoint u hu)).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt (𝓡 4) (𝓡 4) A.sourceGauge.symm u :=
    (A.sourceGauge.symm.contDiff : ContDiff ℝ ∞ A.sourceGauge.symm).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  rw [mfderiv_comp u hp ha, mfderiv_comp u hQ hg, mfderiv_eq_fderiv,
    mfderiv_eq_fderiv, A.sourceGauge.symm.fderiv] at hd
  have hv := congrArg (fun L : E4 →L[ℝ] E4 => L v) hd
  exact hv.trans (coverBaseExtension_mfderiv_apply S.bundle (S.atlas.charts p) c
    (A.sourcePoint u hu) (A.sourceGauge.symm v))

end P026RetainedOrdinaryDifferential
end KnotHolonomy.ContractRevision20261117.SourceForward0306
