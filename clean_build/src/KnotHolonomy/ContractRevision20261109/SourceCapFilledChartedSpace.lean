import KnotHolonomy.ContractRevision20261109.SourceCapFilledProjectionNeighborhood
import KnotHolonomy.ContractRevision20261109.SourceActualBallSmoothAtlas
import KnotHolonomy.ContractRevision20261109.SourceCapHalfspaceModel

/-!
An actual four-dimensional half-space ChartedSpace on the SAME filled cap
and its already constructed topology. Off-axis charts use the original
covering projection and the actual original ball atlas; axis charts use
the same full native chart and the actual original surface coordinates.
The C-infinity compatibility of off-axis/axis chart pairs remains separate.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Metric Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapFilledChartedSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube SourceActualCapCyclicCover
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledChartEmbedding
open SourceCapFilledProjectionNeighborhood SourceCapHalfspaceModel SourceActualBallSmoothAtlas

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capContractibleModelMap (p : CapSurface x) : C(capContractibleChart x d p,EuclideanHalfSpace 2) :=
  ⟨fun a => capSurfaceChart x d p a.val,
    continuous_subtype_val.comp (capSurfaceBallHomeomorph x d p (capContractibleChartRadius x d p)
      (capContractibleChartRadius_target x d p)).continuous⟩

theorem capContractibleModelMap_isOpenEmbedding (p : CapSurface x) :
    IsOpenEmbedding (capContractibleModelMap x d p) :=
  (halfPlaneBall_isOpen (capSurfaceChart x d p p) (capContractibleChartRadius x d p)).isOpenEmbedding_subtypeVal.comp
    (capSurfaceBallHomeomorph x d p (capContractibleChartRadius x d p)
      (capContractibleChartRadius_target x d p)).isOpenEmbedding

def capFullModelEmbedding (p : CapSurface x) : C(CapFullChartDomain x d p,EuclideanHalfSpace 4) :=
  ⟨fun a => nativeCapHalfspaceHomeomorph (capContractibleModelMap x d p a.1,a.2.val),
    nativeCapHalfspaceHomeomorph.continuous.comp
      (((capContractibleModelMap x d p).continuous.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))⟩

theorem capFullModelEmbedding_isOpenEmbedding (p : CapSurface x) :
    IsOpenEmbedding (capFullModelEmbedding x d p) :=
  nativeCapHalfspaceHomeomorph.isOpenEmbedding.comp
    ((capContractibleModelMap_isOpenEmbedding x d p).prodMap isOpen_ball.isOpenEmbedding_subtypeVal)

def capFullModelChart (p : CapSurface x) :
    OpenPartialHomeomorph (CapFullChartDomain x d p) (EuclideanHalfSpace 4) := by
  letI : Nonempty (CapFullChartDomain x d p) := ⟨capFullChartAnchor x d p⟩
  exact (capFullModelEmbedding_isOpenEmbedding x d p).toOpenPartialHomeomorph
    (capFullModelEmbedding x d p)

theorem capFullModelChart_source (p : CapSurface x) : (capFullModelChart x d p).source=univ := rfl

def capFilledAxisChart (n : ℕ) (hn : 0<n) (p : CapSurface x) :
    OpenPartialHomeomorph (CapFilledCarrier x d n) (EuclideanHalfSpace 4) :=
  (capFilledTubeChart x d n hn p).symm.trans (capFullModelChart x d p)

theorem capFilledAxisChart_source (n : ℕ) (hn : 0<n) (p : CapSurface x) :
    (capFilledAxisChart x d n hn p).source=range (capFullChartMap x d n p) := by
  simp only [capFilledAxisChart,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
    capFilledTubeChart_target,capFullModelChart_source,preimage_univ,inter_univ]

theorem capFilledAxisChart_mem_source (n : ℕ) (hn : 0<n) (p : CapSurface x) :
    capBranchInclusion x d n p∈(capFilledAxisChart x d n hn p).source := by
  rw [capFilledAxisChart_source]
  exact capBranchPoint_mem_fullChart x d n p

theorem capFilledAxisChart_actual (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (a : CapFullChartDomain x d p) :
    capFilledAxisChart x d n hn p (capFullChartMap x d n p a)=capFullModelEmbedding x d p a := by
  change capFullModelEmbedding x d p ((capFilledTubeChart x d n hn p).symm
    (capFullChartMap x d n p a))=capFullModelEmbedding x d p a
  have hi : (capFilledTubeChart x d n hn p).symm (capFullChartMap x d n p a)=a :=
    (capFilledTubeChart x d n hn p).left_inv (mem_univ a)
  exact congrArg (capFullModelEmbedding x d p) hi

def capCoverBallProjection (n : ℕ) : C(CapCyclicComplementCover x d n,ClosedBall4) :=
  ⟨fun e => (capCyclicCoverProjection x d n e).val,
    continuous_subtype_val.comp (capCyclicCoverProjection_continuous x d n)⟩

theorem capCoverBallProjection_isLocalHomeomorph (n : ℕ) :
    IsLocalHomeomorph (capCoverBallProjection x d n) := by
  have ho : IsOpen {q : ClosedBall4 | q.val∉sourceCapDivisor x d} :=
    (sourceCapDivisor_closed x d).isOpen_compl.preimage continuous_subtype_val
  exact ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
    (capCyclicCoverProjection_isCovering x d n).isLocalHomeomorph

def capCoverLocalChart (n : ℕ) (e : CapCyclicComplementCover x d n) :
    OpenPartialHomeomorph (CapCyclicComplementCover x d n) (EuclideanHalfSpace 4) :=
  ((capCoverBallProjection_isLocalHomeomorph x d n).localInverseAt e).symm.trans
    (chartAt (EuclideanHalfSpace 4) (capCoverBallProjection x d n e))

theorem capCoverLocalChart_mem_source (n : ℕ) (e : CapCyclicComplementCover x d n) :
    e∈(capCoverLocalChart x d n e).source := by
  constructor
  · exact (capCoverBallProjection_isLocalHomeomorph x d n).self_mem_localInverseAt_target
  · change ((capCoverBallProjection_isLocalHomeomorph x d n).localInverseAt e).symm e∈
      (chartAt (EuclideanHalfSpace 4) (capCoverBallProjection x d n e)).source
    rw [IsLocalHomeomorph.localInverseAt_symm]
    exact mem_chart_source (EuclideanHalfSpace 4) _

def capFilledCoverChart (n : ℕ) (e : CapCyclicComplementCover x d n) :
    OpenPartialHomeomorph (CapFilledCarrier x d n) (EuclideanHalfSpace 4) :=
  (capCoverLocalChart x d n e).lift_openEmbedding (capCoverInclusion_isOpenEmbedding x d n)

theorem capFilledCoverChart_mem_source (n : ℕ) (e : CapCyclicComplementCover x d n) :
    capCoverInclusion x d n e∈(capFilledCoverChart x d n e).source :=
  ⟨e,capCoverLocalChart_mem_source x d n e,rfl⟩

def capFilledChartAt (n : ℕ) (hn : 0<n) :
    CapFilledCarrier x d n → OpenPartialHomeomorph (CapFilledCarrier x d n) (EuclideanHalfSpace 4) :=
  Sum.elim (capFilledCoverChart x d n) (capFilledAxisChart x d n hn)

theorem capFilledChartAt_mem_source (n : ℕ) (hn : 0<n) (z : CapFilledCarrier x d n) :
    z∈(capFilledChartAt x d n hn z).source := by
  cases z with
  | inl e => exact capFilledCoverChart_mem_source x d n e
  | inr p => exact capFilledAxisChart_mem_source x d n hn p

@[instance_reducible]
def capFilledChartedSpace (n : ℕ) (hn : 0<n) :
    ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) where
  atlas := range (capFilledChartAt x d n hn)
  chartAt := capFilledChartAt x d n hn
  mem_chart_source := capFilledChartAt_mem_source x d n hn
  chart_mem_atlas := fun z => ⟨z,rfl⟩

#print axioms capFullModelEmbedding_isOpenEmbedding
#print axioms capFilledAxisChart_actual
#print axioms capCoverBallProjection_isLocalHomeomorph
#print axioms capFilledChartedSpace
end KnotHolonomy.ContractRevision20261109.SourceCapFilledChartedSpace
