import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01OutgoingOrdinaryClockDerivative
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapSphereCoordinates
open KnotHolonomy.ContractRevision20261021.ActualEndOrientationPropagation
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4

private theorem actualOutgoingSpatialFlow_smooth (x : TargetSpectralPoint)
    (d : SourceWorkingDisk x) (t : ℝ) :
    ContDiff ℝ ∞ (fun y : V4 => capFlow x d y t) :=
  (actualCapSphereFlowData x d).smooth.comp (contDiff_id.prodMk contDiff_const)

theorem actualOutgoingSpatialFlow_jacobianContinuous (x : TargetSpectralPoint)
    (d : SourceWorkingDisk x) (y : V4) :
    Continuous (fun t : ℝ => (fderiv ℝ (fun q : V4 => capFlow x d q t) y).det) := by
  let F : V4 × ℝ → V4 := fun z => capFlow x d z.1 z.2
  let A : V4 →L[ℝ] V4 × ℝ := (ContinuousLinearMap.id ℝ V4).prod 0
  have hs : ContDiff ℝ ∞ F := (actualCapSphereFlowData x d).smooth
  have hsplit (t : ℝ) :
      fderiv ℝ (fun q : V4 => capFlow x d q t) y = (fderiv ℝ F (y,t)).comp A := by
    have hj : HasFDerivAt (fun q : V4 => (q,t)) A y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
    exact (((hs.differentiable (by simp) (y,t)).hasFDerivAt).comp y hj).fderiv
  simp only [hsplit]
  apply ContinuousLinearMap.continuous_det.comp
  exact ((ContinuousLinearMap.compL ℝ V4 (V4 × ℝ) V4).flip A).continuous.comp
    ((hs.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id))

theorem actualOutgoingSpatialFlow_jacobian_ne_zero (x : TargetSpectralPoint)
    (d : SourceWorkingDisk x) (y : V4) (t : ℝ) :
    (fderiv ℝ (fun q : V4 => capFlow x d q t) y).det ≠ 0 := by
  let f := fun q : V4 => capFlow x d q t
  let g := fun q : V4 => capFlow x d q (-t)
  have hgf : g ∘ f = id := funext ((actualCapSphereFlowData x d).inverse · t)
  have h := fderiv_comp y ((actualOutgoingSpatialFlow_smooth x d (-t)).differentiable (by simp) (f y))
    ((actualOutgoingSpatialFlow_smooth x d t).differentiable (by simp) y)
  rw [hgf,fderiv_id] at h
  have hd := congrArg ContinuousLinearMap.det h
  intro h0
  change (fderiv ℝ f y).det = 0 at h0
  simpa [ContinuousLinearMap.det, LinearMap.det_comp, h0] using hd

/-- The genuine global flow of the original outgoing ordinary cap field,
at any fixed time, has positive spatial determinant. -/
theorem actualOutgoingSpatialFlow_jacobian_pos (x : TargetSpectralPoint)
    (d : SourceWorkingDisk x) (y : V4) (t : ℝ) :
    0 < (fderiv ℝ (fun q : V4 => capFlow x d q t) y).det := by
  let a := fun r : ℝ => (fderiv ℝ (fun q : V4 => capFlow x d q r) y).det
  have hz : a 0 = 1 := by
    change (fderiv ℝ (fun q : V4 => capFlow x d q 0) y).det = 1
    rw [show (fun q : V4 => capFlow x d q 0) = id from funext (actualCapSphereFlowData x d).zero,
      fderiv_id]
    simp [ContinuousLinearMap.det]
  have hs := scalarOrientationSign_eq_on_preconnected (f := a) isPreconnected_univ
    (actualOutgoingSpatialFlow_jacobianContinuous x d y).continuousOn
    (fun r _ => actualOutgoingSpatialFlow_jacobian_ne_zero x d y r) (mem_univ (0 : ℝ)) (mem_univ t)
  change 0 < a t
  by_contra h
  rw [hz] at hs
  norm_num [nativeScalarOrientationSign,h] at hs

#print axioms actualOutgoingSpatialFlow_jacobian_pos
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
