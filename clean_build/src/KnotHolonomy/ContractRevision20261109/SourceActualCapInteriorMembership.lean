import KnotHolonomy.ContractRevision20261109.SourceActualCapInteriorModel
import KnotHolonomy.ContractRevision20261109.SourceCapInteriorMembrane

/- The original strict ball inequality puts the SAME filled-cap point
in its actual manifold interior, including branch-axis points. This
uses the full native chart at the axis and never differentiates q_n there. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Filter Topology Metric Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapInteriorMembership
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube
open SourceCapHalfspaceModel SourceCapNativeTubeDiffeomorph SourceCapFilledTubeDiffeomorph
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapInteriorModel SourceCapPuncturedProjection
open SourceActualBallSmoothAtlas SourceActualBallSmoothInclusion
open SourceActualCapCyclicCover SourceCapInteriorMembrane

def actualBallEuclideanInterior : TopologicalSpace.Opens E4 :=
  ⟨ball (0:E4) 1,isOpen_ball⟩

def actualBallOpenInterior : TopologicalSpace.Opens ClosedBall4 :=
  ⟨{p | ‖p.val‖ < 1},isOpen_lt continuous_subtype_val.norm continuous_const⟩

def actualBallInteriorHomeomorph : actualBallEuclideanInterior ≃ₜ actualBallOpenInterior where
  toFun p := ⟨⟨p.val,ball_subset_closedBall p.property⟩,by
    change ‖p.val‖ < 1
    have hp : p.val ∈ ball (0:E4) 1 := p.property
    simpa only [mem_ball,dist_zero_right] using hp⟩
  invFun p := ⟨p.val.val,by
    change p.val.val ∈ ball (0:E4) 1
    have hp : ‖p.val.val‖ < 1 := p.property
    simpa only [mem_ball,dist_zero_right] using hp⟩
  left_inv p := rfl
  right_inv p := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk
    (fun p : actualBallEuclideanInterior => ball_subset_closedBall p.property)).subtype_mk
      (fun p => by
        change ‖p.val‖ < 1
        have hp : p.val ∈ ball (0:E4) 1 := p.property
        simpa only [mem_ball,dist_zero_right] using hp)
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
    (fun p : actualBallOpenInterior => by
      change p.val.val ∈ ball (0:E4) 1
      have hp : ‖p.val.val‖ < 1 := p.property
      simpa only [mem_ball,dist_zero_right] using hp)

def actualBallInteriorDiffeomorph :
    actualBallEuclideanInterior ≃ₘ^∞⟮𝓘(ℝ,E4),(𝓡∂ 4)⟯ actualBallOpenInterior where
  toEquiv := actualBallInteriorHomeomorph.toEquiv
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff actualBallOpenInterior
      (actualBallInteriorHomeomorph : actualBallEuclideanInterior → actualBallOpenInterior)).mp
    apply (actualBall_contMDiff_iff_ambient 𝓘(ℝ,E4)
      (fun p : actualBallEuclideanInterior => (actualBallInteriorHomeomorph p).val)).mpr
    change ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ (Subtype.val : actualBallEuclideanInterior → E4)
    exact contMDiff_subtype_val
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff actualBallEuclideanInterior
      (actualBallInteriorHomeomorph.symm : actualBallOpenInterior → actualBallEuclideanInterior)).mp
    change ContMDiff (𝓡∂ 4) 𝓘(ℝ,E4) ∞ (fun p : actualBallOpenInterior => p.val.val)
    exact actualBallSubtype_contMDiff.comp contMDiff_subtype_val

theorem actualBallOpenInterior_boundaryless :
    BoundarylessManifold (𝓡∂ 4) actualBallOpenInterior :=
  actualBallInteriorDiffeomorph.boundarylessManifold (by simp)

theorem actualBallOpenInterior_point (q : actualBallOpenInterior) :
    (𝓡∂ 4).IsInteriorPoint q := by
  letI : BoundarylessManifold (𝓡∂ 4) actualBallOpenInterior := actualBallOpenInterior_boundaryless
  exact BoundarylessManifold.isInteriorPoint

theorem actualBallOpenInterior_point_val (q : actualBallOpenInterior) :
    (𝓡∂ 4).IsInteriorPoint q.val :=
  ((𝓡∂ 4).isInteriorPoint_iff_isInteriorPoint_val (x := q)).mp (actualBallOpenInterior_point q)

theorem actualBall_isInteriorPoint_of_norm_lt_one (p : ClosedBall4) (hp : ‖p.val‖ < 1) :
    (𝓡∂ 4).IsInteriorPoint p :=
  actualBallOpenInterior_point_val ⟨p,hp⟩

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem capBranch_isInteriorPoint (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    letI := capFilledChartedSpace x d n hn
    (𝓡∂ 4).IsInteriorPoint (capBranchInclusion x d n p) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let a : CapSmoothFullDomain x d p :=
    (capContractibleChartPoint x d p,⟨0,mem_ball_self (capLocalNativeRadius_pos x d)⟩)
  have ha : NativeCapProductModel.IsInteriorPoint a := by
    change a ∈ NativeCapProductModel.interior (CapSmoothFullDomain x d p)
    rw [ModelWithCorners.interior_prod]
    constructor
    · exact boundaryModel.isInteriorPoint_iff_isInteriorPoint_val.mpr hp
    · exact BoundarylessManifold.isInteriorPoint
  have h := ((capFilledTubeDiffeomorph x d n hn p).isLocalDiffeomorph a).isInteriorPoint_iff
    (by simp)
  have hq := (𝓡∂ 4).isInteriorPoint_iff_isInteriorPoint_val.mp (h.mp ha)
  have he : ((capFilledTubeDiffeomorph x d n hn p) a).val = capBranchInclusion x d n p :=
    capFullChartMap_axis x d n p (capContractibleChartPoint x d p)
  rwa [he] at hq

theorem capFilled_isInteriorPoint_of_norm_lt_one (z : CapFilledCarrier x d n)
    (hz : ‖(capBranchedProjection x d n z).val‖ < 1) :
    letI := capFilledChartedSpace x d n hn
    (𝓡∂ 4).IsInteriorPoint z := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  cases z with
  | inl e =>
    have hs : capCoverInclusion x d n e ∈ (capProjectionLocalDiffeomorph x d n hn e).source := by
      rw [capProjectionLocalDiffeomorph_source]
      exact capFilledCoverChart_mem_source x d n e
    have h := ((capProjectionLocalDiffeomorph x d n hn e).isLocalDiffeomorphAt
      (𝓡∂ 4) (𝓡∂ 4) ∞ hs).isInteriorPoint_iff (by simp)
    apply h.mpr
    rw [capProjectionLocalDiffeomorph_value x d n hn e _
      (capFilledCoverChart_mem_source x d n e)]
    exact actualBall_isInteriorPoint_of_norm_lt_one _ hz
  | inr p =>
    apply capBranch_isInteriorPoint x d n hn p
    exact ((sourceCap x d).norm_lt_one_iff p).mp hz

theorem capInteriorOpen_of_norm_lt_one (z : CapFilledCarrier x d n)
    (hz : ‖(capBranchedProjection x d n z).val‖ < 1) : z ∈ capInteriorOpen x d n hn :=
  capFilled_isInteriorPoint_of_norm_lt_one x d n hn z hz

#print axioms actualBall_isInteriorPoint_of_norm_lt_one
#print axioms capFilled_isInteriorPoint_of_norm_lt_one
end KnotHolonomy.ContractRevision20261109.SourceActualCapInteriorMembership
