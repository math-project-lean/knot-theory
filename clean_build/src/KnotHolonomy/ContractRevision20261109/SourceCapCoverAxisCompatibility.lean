import KnotHolonomy.ContractRevision20261109.SourceCapAxisCoverCompatibility

/-!
The inverse off-axis-to-axis chart change is smooth on the ACTUAL overlap.
The continuous existing inverse selects a germ of the unchanged q_n; its
smoothness follows from the original off-axis local inverse and the exact
projection readback. No global root or new smooth inverse is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapCoverAxisCompatibility
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Geometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCyclicCover SourceActualCapLocalNativeTube SourceActualCapNativeLocalRoot
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledChartEmbedding
open SourceCapFilledProjectionNeighborhood SourceCapFilledChartedSpace
open SourceCapSmoothChartReadback SourceCapCoverChartReadback SourceCapAxisCoverCompatibility
open SourceCapHalfspaceModel SourceCapNativeTubeDiffeomorph SourceCapFullModelDiffeomorph
open SourceActualBallSmoothAtlas

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capCoverAxisNativeParameters (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (e : CapCyclicComplementCover x d n) (a : EuclideanHalfSpace 4) : CapFullChartDomain x d p :=
  (capFilledTubeChart x d n hn p).symm ((capFilledCoverChart x d n e).symm a)

def capCoverAxisBaseParameters (n : ℕ) (p : CapSurface x)
    (e : CapCyclicComplementCover x d n) (a : EuclideanHalfSpace 4) : CapFullChartDomain x d p :=
  (capBaseTubeChart x d p).symm ((capCoverBaseChart x d n e).symm a)

theorem capCoverAxis_point_in_fullChart (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (e : CapCyclicComplementCover x d n) (a : EuclideanHalfSpace 4)
    (ha : a∈((capFilledCoverChart x d n e).symm.trans (capFilledAxisChart x d n hn p)).source) :
    (capFilledCoverChart x d n e).symm a∈range (capFullChartMap x d n p) := by
  have h := ha.2
  rwa [capFilledAxisChart_source] at h

theorem capCoverAxisNativeParameters_continuousAt (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (e : CapCyclicComplementCover x d n) (a : EuclideanHalfSpace 4)
    (ha : a∈((capFilledCoverChart x d n e).symm.trans (capFilledAxisChart x d n hn p)).source) :
    ContinuousAt (capCoverAxisNativeParameters x d n hn p e) a := by
  have hz : (capFilledCoverChart x d n e).symm a∈(capFilledTubeChart x d n hn p).target := by
    rw [capFilledTubeChart_target]
    exact capCoverAxis_point_in_fullChart x d n hn p e a ha
  exact ((capFilledTubeChart x d n hn p).symm.continuousAt hz).comp
    ((capFilledCoverChart x d n e).symm.continuousAt ha.1)

theorem capCoverAxisNativeParameters_projection (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (e : CapCyclicComplementCover x d n) (a : EuclideanHalfSpace 4)
    (ha : a∈((capFilledCoverChart x d n e).symm.trans (capFilledAxisChart x d n hn p)).source) :
    capFullLocalProductCover x d n p (capCoverAxisNativeParameters x d n hn p e a)=
      capCoverAxisBaseParameters x d n p e a := by
  have h := capFilledTubeChart_inverse_projection x d n hn p
    ((capFilledCoverChart x d n e).symm a) (capCoverAxis_point_in_fullChart x d n hn p e a ha)
  rw [capFilledCoverChart_projection_inverse x d n e a ha.1] at h
  exact h

theorem capCoverAxisNativeParameters_base (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (e : CapCyclicComplementCover x d n) (a : EuclideanHalfSpace 4)
    (ha : a∈((capFilledCoverChart x d n e).symm.trans (capFilledAxisChart x d n hn p)).source) :
    (capCoverAxisNativeParameters x d n hn p e a).1=(capCoverAxisBaseParameters x d n p e a).1 := by
  have h := congrArg (fun q : CapFullChartDomain x d p => q.1)
    (capCoverAxisNativeParameters_projection x d n hn p e a ha)
  exact h

theorem capCoverAxisNativeParameters_normal (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (e : CapCyclicComplementCover x d n) (a : EuclideanHalfSpace 4)
    (ha : a∈((capFilledCoverChart x d n e).symm.trans (capFilledAxisChart x d n hn p)).source) :
    coverMap n (capCoverAxisNativeParameters x d n hn p e a).2.val=
      (capCoverAxisBaseParameters x d n p e a).2.val :=
  congrArg (fun q : CapFullChartDomain x d p => q.2.val)
    (capCoverAxisNativeParameters_projection x d n hn p e a ha)

theorem capCoverAxisNativeParameters_nonzero (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (e : CapCyclicComplementCover x d n) (a : EuclideanHalfSpace 4)
    (ha : a∈((capFilledCoverChart x d n e).symm.trans (capFilledAxisChart x d n hn p)).source) :
    (capCoverAxisNativeParameters x d n hn p e a).2.val≠0 := by
  have hz : (capFilledCoverChart x d n e).symm a∈(capFilledTubeChart x d n hn p).target := by
    rw [capFilledTubeChart_target]
    exact capCoverAxis_point_in_fullChart x d n hn p e a ha
  apply capFullChart_normal_ne_zero_of_cover x d n p
  change capFullChartMap x d n p ((capFilledTubeChart x d n hn p).symm
    ((capFilledCoverChart x d n e).symm a))∈range (capCoverInclusion x d n)
  have hf : capFullChartMap x d n p ((capFilledTubeChart x d n hn p).symm
      ((capFilledCoverChart x d n e).symm a))=(capFilledCoverChart x d n e).symm a :=
    (capFilledTubeChart x d n hn p).right_inv hz
  rw [hf]
  exact capFilledCoverChart_source_cover x d n e _ ((capFilledCoverChart x d n e).map_target ha.1)

theorem capCoverAxisBaseParameters_smoothAt (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (e : CapCyclicComplementCover x d n) (a : EuclideanHalfSpace 4)
    (ha : a∈((capFilledCoverChart x d n e).symm.trans (capFilledAxisChart x d n hn p)).source) :
    ContMDiffAt (𝓡∂ 4) NativeCapProductModel ∞ (capCoverAxisBaseParameters x d n p e) a := by
  have hb := capFilledCoverChart_target_subset x d n e ha.1
  have ht : (capCoverBaseChart x d n e).symm a∈(capBaseTubeChart x d p).target := by
    rw [capBaseTubeChart_target,←capFilledCoverChart_projection_inverse x d n e a ha.1]
    have hz := capCoverAxis_point_in_fullChart x d n hn p e a ha
    rw [capFullChart_range_eq_projection_preimage x d n hn p] at hz
    exact hz
  have hbi := (contMDiffOn_symm_of_mem_maximalAtlas (capCoverBaseChart_maximal x d n e) a hb).contMDiffAt
    ((capCoverBaseChart x d n e).open_target.mem_nhds hb)
  exact ((capBaseTubeChart_inverse_smoothOn x d p _ ht).contMDiffAt
    ((capBaseTubeChart x d p).open_target.mem_nhds ht)).comp a hbi

theorem capCoverAxisNativeParameters_smoothAt (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (e : CapCyclicComplementCover x d n) (a : EuclideanHalfSpace 4)
    (ha : a∈((capFilledCoverChart x d n e).symm.trans (capFilledAxisChart x d n hn p)).source) :
    ContMDiffAt (𝓡∂ 4) NativeCapProductModel ∞ (capCoverAxisNativeParameters x d n hn p e) a := by
  let D := ((capFilledCoverChart x d n e).symm.trans (capFilledAxisChart x d n hn p)).source
  have hD : D∈𝓝 a :=
    ((capFilledCoverChart x d n e).symm.trans (capFilledAxisChart x d n hn p)).open_source.mem_nhds ha
  have hw := capCoverAxisBaseParameters_smoothAt x d n hn p e a ha
  have hz := capCoverAxisNativeParameters_nonzero x d n hn p e a ha
  obtain ⟨r,hr,heq⟩ := actualAngleCover_exists_local_inverse n hn.ne'
    (capCoverAxisNativeParameters x d n hn p e a).2.val hz
  have hwt : (capCoverAxisBaseParameters x d n p e a).2.val∈r.target := by
    rw [←capCoverAxisNativeParameters_normal x d n hn p e a ha,heq _ hr]
    exact r.map_source hr
  have hwn : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,E2) ∞
      (fun b => (capCoverAxisBaseParameters x d n p e b).2.val) a :=
    (contMDiff_subtype_val (U := capSmoothNormalDisk x d)).contMDiffAt.comp a hw.snd
  have hri := ((r.contMDiffOn_invFun _ hwt).contMDiffAt (r.open_target.mem_nhds hwt)).comp a hwn
  have hc : ContinuousAt (fun b => (capCoverAxisNativeParameters x d n hn p e b).2.val) a :=
    continuous_subtype_val.continuousAt.comp
      (capCoverAxisNativeParameters_continuousAt x d n hn p e a ha).snd
  have hnrm : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,E2) ∞
      (fun b => (capCoverAxisNativeParameters x d n hn p e b).2.val) a := by
    apply hri.congr_of_eventuallyEq
    filter_upwards [hD,hc.preimage_mem_nhds (r.open_source.mem_nhds hr)] with b hb hbr
    change (capCoverAxisNativeParameters x d n hn p e b).2.val=
      r.symm (capCoverAxisBaseParameters x d n p e b).2.val
    change (capCoverAxisNativeParameters x d n hn p e b).2.val∈r.source at hbr
    rw [←capCoverAxisNativeParameters_normal x d n hn p e b hb,
      heq (capCoverAxisNativeParameters x d n hn p e b).2.val hbr]
    exact (r.left_inv hbr).symm
  apply ContMDiffAt.prodMk
  · apply hw.fst.congr_of_eventuallyEq
    filter_upwards [hD] with b hb
    exact capCoverAxisNativeParameters_base x d n hn p e b hb
  · exact (ContMDiffAt.subtypeVal_comp_iff (capSmoothNormalDisk x d) _ _).mp hnrm

theorem capCoverAxisTransition_smoothOn (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (e : CapCyclicComplementCover x d n) :
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞
      ((capFilledCoverChart x d n e).symm.trans (capFilledAxisChart x d n hn p))
      ((capFilledCoverChart x d n e).symm.trans (capFilledAxisChart x d n hn p)).source := by
  intro a ha
  exact ((capFullModelEmbedding_smooth x d p).contMDiffAt.comp a
    (capCoverAxisNativeParameters_smoothAt x d n hn p e a ha)).contMDiffWithinAt

#print axioms capCoverAxisNativeParameters_smoothAt
#print axioms capCoverAxisTransition_smoothOn
end KnotHolonomy.ContractRevision20261109.SourceCapCoverAxisCompatibility
