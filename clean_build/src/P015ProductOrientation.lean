import P015FullProductAtlas

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology Filter
open scoped ContDiff Topology Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Product

theorem liftDerivative_det (L : BoundaryCoord →L[ℝ] BoundaryCoord) :
    (liftDerivative L).toLinearMap.det = L.toLinearMap.det := by
  change (L.toLinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).det = _
  rw [LinearMap.det_prodMap,LinearMap.det_id,mul_one]

theorem chart_transition_det {Y : Type*} [TopologicalSpace Y]
    (e f : OpenPartialHomeomorph Y BoundaryCoord) (a b : ℝ) (q : Model)
    (h : ContDiffOn ℝ ∞ (fun z => f (e.symm z)) (e.symm.trans f).source)
    (hq : q ∈ ((chart e a).symm.trans (chart f b)).source) :
    (fderiv ℝ (fun z => ((chart e a).symm.trans (chart f b)) z) q).toLinearMap.det =
      (fderiv ℝ (fun z => f (e.symm z)) q.1).toLinearMap.det := by
  have hq' : q.1 ∈ (e.symm.trans f).source := by
    rw [chart_transition_source_set] at hq
    exact hq.1
  have hd := (h.differentiableOn (by simp)).differentiableAt
    ((e.symm.trans f).open_source.mem_nhds hq')
  rw [chart_transition_eq_liftMap,
    (liftMap_hasFDerivAt _ (b-a) q _ hd.hasFDerivAt).fderiv]
  exact liftDerivative_det _

theorem rawTranslate_orientation (a : ℝ) (q : Model) :
    (fderiv ℝ (rawTranslate a : Model → Model) q).toLinearMap.det = 1 := by
  rw [rawTranslate_fderiv]
  exact LinearMap.det_id

theorem rawReflection_orientation (q : Model) :
    (fderiv ℝ (rawReflection : Model → Model) q).toLinearMap.det = -1 := by
  rw [(rawReflection_hasFDerivAt q).fderiv]
  change ((LinearMap.id : BoundaryCoord →ₗ[ℝ] BoundaryCoord).prodMap
    (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)).det = -1
  rw [LinearMap.det_prodMap,LinearMap.det_id,one_mul]
  simp

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Product

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open GG41Product
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- Boundary orientation followed by the literal positive raw-time direction. -/
def outgoingCylinderOrientation (i : OutgoingChartIndex x d n hn) (q : GG41Product.Model) : ℝ :=
  outgoingBoundaryOrientation x d n hn i.val q.1

theorem outgoingCylinderOrientation_sq (i : OutgoingChartIndex x d n hn)
    (q : GG41Product.Model) : outgoingCylinderOrientation x d n hn i q ^ 2 = 1 :=
  outgoingBoundaryOrientation_sq x d n hn i.val q.1

theorem outgoingCylinderOrientation_transition
    (i j : OutgoingChartIndex x d n hn) (a b : ℝ) (q : GG41Product.Model)
    (hq : q ∈ ((outgoingCylinderChart x d n hn i a).symm.trans
      (outgoingCylinderChart x d n hn j b)).source) :
    let F := fun z => ((outgoingCylinderChart x d n hn i a).symm.trans
      (outgoingCylinderChart x d n hn j b)) z
    0 < outgoingCylinderOrientation x d n hn j (F q) *
      (fderiv ℝ F q).toLinearMap.det * outgoingCylinderOrientation x d n hn i q := by
  dsimp only
  have hq' : q.1 ∈ ((outgoingFixedBoundaryChart x d n hn i).symm.trans
      (outgoingFixedBoundaryChart x d n hn j)).source := by
    change q ∈ ((chart (outgoingFixedBoundaryChart x d n hn i) a).symm.trans
      (chart (outgoingFixedBoundaryChart x d n hn j) b)).source at hq
    rw [chart_transition_source_set] at hq
    exact hq.1
  change 0 < outgoingBoundaryOrientation x d n hn j.val
    (((chart (outgoingFixedBoundaryChart x d n hn i) a).symm.trans
      (chart (outgoingFixedBoundaryChart x d n hn j) b)) q).1 *
    (fderiv ℝ (fun z => ((chart (outgoingFixedBoundaryChart x d n hn i) a).symm.trans
      (chart (outgoingFixedBoundaryChart x d n hn j) b)) z) q).toLinearMap.det *
    outgoingBoundaryOrientation x d n hn i.val q.1
  rw [chart_transition_det (outgoingFixedBoundaryChart x d n hn i)
    (outgoingFixedBoundaryChart x d n hn j) a b q
    (outgoingBoundaryChart_transition_smooth x d n hn i.val j.val) hq,
    chart_transition_apply]
  exact outgoingBoundaryOrientation_transition x d n hn i.val j.val q.1 hq'

#print axioms outgoingCylinderOrientation_transition
#print axioms rawReflection_orientation

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
