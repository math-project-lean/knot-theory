import Relative820ClosurePrincipleV3
import Relative819TendstoZero
import Original818LiteralApproach
import Original782ActualLocalLeg
import GG03ActualRegisteredLocalFullDistancesV2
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
theorem native820_axis_box_topology (hS:S.GeometryConditions) (p:Completion.Surface d.disk)
    (a:axisPlane) (δ:ℝ) (q:axisBox a δ) (v:ℕ→axisBox a δ) (lim:Tendsto v atTop (𝓝 q)):
    let G:=actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
    Tendsto (fun i=>ambientIntrinsic 𝓘(ℝ,Model 4) G (range (originalBoxPos (a:=a) (R:=δ))) (originalBoxPos q) (originalBoxPos (v i))) atTop (𝓝 0):=by
  intro G
  have o:=original786_fullBox_openEmbedding a δ
  apply relative819_tendsto_zero 𝓘(ℝ,Model 4) G (actualCoverMetricTensor_positive n _ _) (Native782.native782_quadratic_continuous x d S hS p)
    _ o.isOpen_range (originalBoxPos q) ⟨_,rfl⟩ atTop _ _ tendsto_const_nhds
  exact (o.continuous.continuousAt.tendsto.comp lim)

variable {EE HH M:Type*} [NormedAddCommGroup EE] [InnerProductSpace ℝ EE] [FiniteDimensional ℝ EE]
  [TopologicalSpace HH] (I:ModelWithCorners ℝ EE HH) [TopologicalSpace M] [ChartedSpace HH M]
  [IsManifold I ∞ M] [LocallyCompactSpace M] [T2Space M] [SigmaCompactSpace M]
theorem original820_all_full_piece_endpoints (hS:S.GeometryConditions) (p:Completion.Surface d.disk)
    (a:axisPlane) (δ:ℝ) (B:C(axisBox a δ,M)) (emb:IsOpenEmbedding B)
    (GT:∀ q:M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (pos:∀q v,v≠0 → 0<GT q v v) (cg:Continuous (fun z:TangentBundle I M=>GT z.proj z.2 z.2)) :
    let G:=actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
    let D:=fun u v:axisBox a δ=>ambientIntrinsic 𝓘(ℝ,Model 4) G (range (originalBoxPos (a:=a) (R:=δ))) (originalBoxPos u) (originalBoxPos v)
    let T:=fun u v:axisBox a δ=>ambientIntrinsic I GT (range B) (B u) (B v)
    (∀u v:punctBox (a:=a) (R:=δ),D (incDiskBox u) (incDiskBox v)=T (incDiskBox u) (incDiskBox v)) →
    ∀u v,D u v=T u v:=by
  intro G D T eq
  apply relative820_all_endpoints incDiskBox D T
    (fun u v=>ambientIntrinsic_symm _ _ _ _ _)
    (fun u v=>ambientIntrinsic_symm _ _ _ _ _)
    (fun u v w=>ambientIntrinsic_triangle _ _ _ _ _ _)
    (fun u v w=>ambientIntrinsic_triangle _ _ _ _ _ _) _ eq
  intro z
  obtain ⟨u,lim⟩:=original818_literal_punctured_approach a δ z
  refine ⟨u,native820_axis_box_topology x d n S hS p a δ z _ lim,?_⟩
  exact relative819_tendsto_zero I GT pos cg (range B) emb.isOpen_range (B z) ⟨_,rfl⟩ atTop _ _
    tendsto_const_nhds (B.continuous.continuousAt.tendsto.comp lim)
#print axioms original820_all_full_piece_endpoints
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
