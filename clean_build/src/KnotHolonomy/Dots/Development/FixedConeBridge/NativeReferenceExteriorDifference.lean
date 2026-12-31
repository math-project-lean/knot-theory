import KnotHolonomy.Dots.Development.FixedConeBridge.NativeReferenceDifferenceCoefficients

/-! The actual exterior part of the original reference Hessian difference.
The constructed cutoff is one near the knot, and the same coefficient is
bounded on the genuine compact exterior. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 300000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm

/-- Literal localization remainder of the two actual original outputs.
The derivative terms in both Hessians cancel before scalar localization. -/
theorem nativeReferenceDifferenceH_localization_remainder_ae (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (omega omega' : ℝ) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    ((nativeReferenceDifferenceH K hnu z₀ omega omega' u hu -
      nativeReferenceDifferenceH K hnu z₀ omega omega' (nativeInnerLocalized K u)
        (nativeInnerLocalized_compact K nu z₀ u hu) : H K nu) : Complement K → RealForm) =ᵐ[
      patchedConeMeasure K nu] (fun p => (1 - nativeInnerRadialCutoff K p) •
        ((omega' - omega) • spatialConnectionBlock (nativeReferenceUnitCoefficient K nu z₀ p)
          (fieldCoordinates K nu z₀ (smoothNativeField K u) p))) := by
  filter_upwards [nativeReferenceDifferenceH_ae K hnu z₀ omega omega' u hu,
    nativeReferenceDifferenceH_ae K hnu z₀ omega omega' (nativeInnerLocalized K u)
      (nativeInnerLocalized_compact K nu z₀ u hu),
    Lp.coeFn_sub (nativeReferenceDifferenceH K hnu z₀ omega omega' u hu)
      (nativeReferenceDifferenceH K hnu z₀ omega omega' (nativeInnerLocalized K u)
        (nativeInnerLocalized_compact K nu z₀ u hu))] with p hd hl hs
  rw [hs, Pi.sub_apply, hd, hl, nativeInnerLocalized_coordinates]
  change _ - (omega' - omega) •
    (spatialConnectionBlockBilinear (nativeReferenceUnitCoefficient K nu z₀ p)
      (nativeInnerRadialCutoff K p • fieldCoordinates K nu z₀ (smoothNativeField K u) p)) = _
  rw [map_smul]
  change (omega' - omega) • spatialConnectionBlock (nativeReferenceUnitCoefficient K nu z₀ p) _ -
    (omega' - omega) • (nativeInnerRadialCutoff K p •
      spatialConnectionBlock (nativeReferenceUnitCoefficient K nu z₀ p) _) = _
  module

/-- Genuine pointwise exterior estimate with its geometric coefficient bound
derived on the true compact exterior, and zero on the actual inner plateau. -/
theorem nativeReferenceExterior_action_bound (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (omega omega' : ℝ) (u : SmoothExtended K) (p : Complement K) :
    ‖(1 - nativeInnerRadialCutoff K p) • ((omega' - omega) •
      spatialConnectionBlock (nativeReferenceUnitCoefficient K nu z₀ p)
        (fieldCoordinates K nu z₀ (smoothNativeField K u) p))‖ ≤
      (4 * nativeReferenceExteriorBound K hnu z₀ * |omega' - omega|) *
        ‖fieldCoordinates K nu z₀ (smoothNativeField K u) p‖ := by
  have hC := nativeReferenceExteriorBound_nonneg K hnu z₀
  by_cases hp : p ∈ complementTubeBall K (nativeInnerCutoffCoreRadius K)
  · rw [(nativeInnerRadialCutoff_one_germ K hp).eq_of_nhds, sub_self, zero_smul, norm_zero]
    positivity
  · have hB := nativeReferenceExteriorBound_coefficient K hnu z₀ p hp
    have hchi : ‖1 - nativeInnerRadialCutoff K p‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (nativeInnerRadialCutoff_le_one K p))]
      linarith [nativeInnerRadialCutoff_nonneg K p]
    have hblock : ‖spatialConnectionBlock (nativeReferenceUnitCoefficient K nu z₀ p)
        (fieldCoordinates K nu z₀ (smoothNativeField K u) p)‖ ≤
        4 * nativeReferenceExteriorBound K hnu z₀ *
          ‖fieldCoordinates K nu z₀ (smoothNativeField K u) p‖ :=
      (norm_spatialConnectionBlock_le _ _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) (norm_nonneg _))
    rw [norm_smul, norm_smul, Real.norm_eq_abs (omega' - omega)]
    calc
      _ ≤ 1 * (|omega' - omega| * (4 * nativeReferenceExteriorBound K hnu z₀ *
          ‖fieldCoordinates K nu z₀ (smoothNativeField K u) p‖)) :=
        mul_le_mul hchi (mul_le_mul_of_nonneg_left hblock (abs_nonneg _))
          (mul_nonneg (abs_nonneg _) (norm_nonneg _)) zero_le_one
      _ = _ := by ring

/-- The actual L2 remainder after the proved inner localization is bounded
by the original input norm, uniformly in every real holonomy difference. -/
theorem nativeReferenceDifferenceH_exterior_norm_le (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (omega omega' : ℝ) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    ‖nativeReferenceDifferenceH K hnu z₀ omega omega' u hu -
      nativeReferenceDifferenceH K hnu z₀ omega omega' (nativeInnerLocalized K u)
        (nativeInnerLocalized_compact K nu z₀ u hu)‖ ≤
      (4 * nativeReferenceExteriorBound K hnu.ne' z₀ * |omega' - omega|) *
        ‖toH K nu z₀ (smoothNativeField K u) (smoothNativeField_memL2 K hnu z₀ u hu)‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [nativeReferenceDifferenceH_localization_remainder_ae K hnu z₀ omega omega' u hu,
    toH_ae K nu z₀ (smoothNativeField K u) (smoothNativeField_memL2 K hnu z₀ u hu)] with p hr hu
  rw [hr, hu]
  exact nativeReferenceExterior_action_bound K hnu.ne' z₀ omega omega' u p

end KnotHolonomy.Dots.Development.FixedConeBridge
