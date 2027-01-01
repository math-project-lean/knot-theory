import Incoming716Separation
import Original820FullEndpoints
import Intrinsic805CompletionTransport
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open ASDGeometry ASDAdjoint
open SourceActualSeifertCap
open GG01 GG25Canonical ASDNormalConventions
open SourceCapBranchedTopology SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceActualCapContractibleCharts
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
theorem native828_relative_separates (hS:S.GeometryConditions) (p:Completion.Surface d.disk)
    (U:Set (Model 4)) (a b:Model 4) :
    let G:=actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
    ambientIntrinsic 𝓘(ℝ,Model 4) G U a b=0 → a=b := by
  intro G zero
  apply (locallyCompactPhysicalIntrinsic_eq_zero_iff 𝓘(ℝ,Model 4) G
    (actualCoverMetricTensor_positive n _ _) (Native782.native782_quadratic_continuous x d S hS p) a b).mp
  apply le_antisymm _ bot_le
  calc ambientIntrinsic 𝓘(ℝ,Model 4) G univ a b ≤ ambientIntrinsic 𝓘(ℝ,Model 4) G U a b := by
         unfold ambientIntrinsic
         apply le_iInf
         intro l
         exact iInf_le_of_le ⟨l.val,ambientPathLength_mono 𝓘(ℝ,Model 4) (subset_univ U) l.property⟩ le_rfl
       _ = 0 := zero

theorem native828_completion_injective (hS:S.GeometryConditions) (p:Completion.Surface d.disk)
    (a:axisPlane) (δ:ℝ) :
    let G:=actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
    let U:=range (originalBoxPos (a:=a) (R:=δ))
    let r : axisBox a δ → U := fun q=>⟨originalBoxPos q,⟨q,rfl⟩⟩
    let D:=intrinsic805PseudoEMetric 𝓘(ℝ,Model 4) G U
    letI : PseudoEMetricSpace U := D
    letI : EDist U := D.toEDist
    letI : UniformSpace U := D.toUniformSpace
    letI : TopologicalSpace U := D.toUniformSpace.toTopologicalSpace
    Injective (fun q=>(r q : UniformSpace.Completion U)) := by
  intro G U r D
  letI : PseudoEMetricSpace U := D
  letI : EDist U := D.toEDist
  letI : UniformSpace U := D.toUniformSpace
  letI : TopologicalSpace U := D.toUniformSpace.toTopologicalSpace
  letI : EMetricSpace U := { D with
    eq_of_edist_eq_zero := fun h=>Subtype.ext (native828_relative_separates x d n S hS p U _ _ h) }
  intro q q' eq
  have er : r q = r q' := UniformSpace.Completion.coe_injective U eq
  exact (original786_fullBox_openEmbedding a δ).injective (congrArg Subtype.val er)
#print axioms native828_relative_separates
#print axioms native828_completion_injective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
