import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.SpatialLinearL2Transport
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.SpatialLocalCompactAssembly

/-!
# Actual return of frozen-coordinate localizations

The scalar cutoff is returned through the inverse of the genuine linear
coordinate change.  Its representative is exactly `phi (e.symm x)` times
the original physical L² vector.  The finite local assembly therefore works
with different frozen linear coordinates at different points.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

open Set Function Filter Topology MeasureTheory
open scoped BoundedContinuousFunction SchwartzMap

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge

open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.FixedConeBridge
open SU2OneForm SpatialHessian

/-- The literal returned scalar cutoff in the original spatial coordinates. -/
def spatialLinearReturnedCutoff (e : Spatial ≃L[ℝ] Spatial) (phi : 𝓢(Spatial, ℝ)) :
    Spatial →ᵇ ℝ :=
  phi.toBoundedContinuousFunction.compContinuous ⟨e.symm, e.symm.continuous⟩

@[simp] theorem spatialLinearReturnedCutoff_apply (e : Spatial ≃L[ℝ] Spatial)
    (phi : 𝓢(Spatial, ℝ)) (x : Spatial) :
    spatialLinearReturnedCutoff e phi x = phi (e.symm x) := rfl

/-- Exact return of a local scalar cutoff under the actual determinant-based
L² pullback.  The coordinate change may be arbitrary and invertible. -/
theorem spatialLinearPullback_localCutoff_return (e : Spatial ≃L[ℝ] Spatial)
    (phi : 𝓢(Spatial, ℝ)) :
    (spatialLinearPullback e.symm).comp
      ((spatialRealScalarProduct phi).comp (spatialLinearPullback e)) =
      spatialRealBoundedScalar (spatialLinearReturnedCutoff e phi) := by
  ext u : 1
  apply Lp.ext
  filter_upwards [spatialLinearPullback_ae e.symm
      (spatialRealScalarProduct phi (spatialLinearPullback e u)),
    (spatialLinear_quasiMeasurePreserving e.symm).ae_eq_comp
      (spatialRealScalarProduct_ae phi (spatialLinearPullback e u)),
    (spatialLinear_quasiMeasurePreserving e.symm).ae_eq_comp
      (spatialLinearPullback_ae e u),
    spatialRealBoundedScalar_ae (spatialLinearReturnedCutoff e phi) u]
    with x hret hcut hpull hscalar
  simp only [Function.comp_apply] at hcut hpull
  change spatialLinearPullback e.symm
    (spatialRealScalarProduct phi (spatialLinearPullback e u)) x =
    spatialRealBoundedScalar (spatialLinearReturnedCutoff e phi) u x
  rw [hret, hcut, hpull, hscalar, e.apply_symm_apply]
  rfl

/-- Compact local values remain compact after the genuine inverse return. -/
theorem spatialLinearReturnedCutoff_isCompact
    {D : Type*} [SeminormedAddCommGroup D] [NormedSpace ℝ D]
    (V : D →L[ℝ] RealSpatialL2) (e : Spatial ≃L[ℝ] Spatial) (phi : 𝓢(Spatial, ℝ))
    (hc : IsCompactOperator ((spatialRealScalarProduct phi).comp ((spatialLinearPullback e).comp V))) :
    IsCompactOperator ((spatialRealBoundedScalar (spatialLinearReturnedCutoff e phi)).comp V) := by
  have h : IsCompactOperator ((spatialLinearPullback e.symm).comp
      ((spatialRealScalarProduct phi).comp ((spatialLinearPullback e).comp V))) :=
    hc.clm_comp (spatialLinearPullback e.symm)
  have heq : (spatialLinearPullback e.symm).comp
      ((spatialRealScalarProduct phi).comp ((spatialLinearPullback e).comp V)) =
      (spatialRealBoundedScalar (spatialLinearReturnedCutoff e phi)).comp V := by
    rw [← spatialLinearPullback_localCutoff_return]
    rfl
  rwa [heq] at h

/-- Exact global finite assembly for varying frozen linear coordinates.
The local compactness inputs are subsequently supplied by actual H¹ maps. -/
theorem spatialCompact_of_local_frozen_cutoffs
    {D : Type*} [SeminormedAddCommGroup D] [NormedSpace ℝ D]
    (V : D →L[ℝ] RealSpatialL2) (S : Set Spatial) (hS : IsCompact S)
    (hs : ∀ u : D, ∀ᵐ x : Spatial ∂volume, x ∉ S → V u x = 0)
    (e : S → Spatial ≃L[ℝ] Spatial) (phi : S → 𝓢(Spatial, ℝ))
    (hcone : ∀ p : S, ∀ᶠ y : Spatial in 𝓝 ((e p).symm p), phi p y = 1)
    (hlocal : ∀ p : S,
      IsCompactOperator ((spatialRealScalarProduct (phi p)).comp ((spatialLinearPullback (e p)).comp V))) :
    IsCompactOperator V := by
  apply spatialCompact_of_local_cutoffs V S hS hs
    (fun p => spatialLinearReturnedCutoff (e p) (phi p))
  · intro p
    exact ((e p).symm.continuous.tendsto (p : Spatial)).eventually (hcone p)
  · intro p
    exact spatialLinearReturnedCutoff_isCompact V (e p) (phi p) (hlocal p)

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
