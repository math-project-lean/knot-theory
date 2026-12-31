import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeSmoothCore
import KnotHolonomy.Dots.Development.SphereIntegration.ComplementTubeBall

/-! Actual local-to-global physical bounds use the compact true exterior and
finite native cone volume. No completion or self-adjoint domain is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood SphereIntegration

/-- A bound on any genuine positive smaller tube, together with smoothness,
gives a global physical coefficient bound by compactness of its true exterior. -/
theorem smoothNativeField_global_bound (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (u : SmoothExtended K) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (bound : ℝ) (hbound : ∀ p ∈ complementTubeBall K R,
      ‖fieldCoordinates K nu z₀ (smoothNativeField K u) p‖ ≤ bound) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p, ‖fieldCoordinates K nu z₀ (smoothNativeField K u) p‖ ≤ B := by
  obtain ⟨C, hC⟩ := (complementTubeBall_compl_isCompact K hR hRt).exists_bound_of_continuousOn
    (smoothNativeField_coordinates_continuous K hnu z₀ u).continuousOn
  refine ⟨max 0 (max bound C), le_max_left _ _, ?_⟩
  intro p
  by_cases hp : p ∈ complementTubeBall K R
  · exact (hbound p hp).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hC p hp).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Actual L2 admission is derived from the proved bound and finite cone measure. -/
theorem smoothNativeField_memL2_of_tube_bound (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (u : SmoothExtended K) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (bound : ℝ) (hbound : ∀ p ∈ complementTubeBall K R,
      ‖fieldCoordinates K nu z₀ (smoothNativeField K u) p‖ ≤ bound) :
    NativeMemL2 K nu z₀ (smoothNativeField K u) := by
  let := patchedConeMeasure_isFinite K hnu
  obtain ⟨B, _, hB⟩ := smoothNativeField_global_bound K hnu.ne' z₀ u hR hRt bound hbound
  exact MemLp.of_bound (smoothNativeField_coordinates_continuous K hnu.ne' z₀ u).aestronglyMeasurable
    B (Eventually.of_forall hB)

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
