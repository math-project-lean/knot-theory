import KnotHolonomy.Dots.Development.FixedConeBridge.NativeDescentProjection

/-! Exact native L2 tube localization of the actual degree-normalized descent.
The global lift discards the exterior. Its adjoint composition is the literal
indicator restriction, rather than an asserted global inverse. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm
open SphereIntegration ReferenceConnection
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

private theorem tube_measurable (K : Representative) {R : ℝ}
    (hR : R ≤ innerRadius K) : MeasurableSet (complementTubeBall K R) :=
  (complementTubeBall_isOpen K
    (hR.trans ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le)).measurableSet

/-- Actual zero-extension of the restriction to the true native tube, inside
the original global H carrier. -/
def nativeTubeRestrictionL2 (K : Representative) (nu : ℝ) {R : ℝ}
    (hR : R ≤ innerRadius K) (v : H K nu) : H K nu :=
  ((Lp.memLp v).indicator (tube_measurable K hR)).toLp
    ((complementTubeBall K R).indicator v)

theorem nativeTubeRestrictionL2_ae (K : Representative) (nu : ℝ) {R : ℝ}
    (hR : R ≤ innerRadius K) (v : H K nu) :
    nativeTubeRestrictionL2 K nu hR v =ᵐ[patchedConeMeasure K nu]
      (complementTubeBall K R).indicator v := MemLp.coeFn_toLp _

/-- The native pairing sees precisely the true restricted patched measure. -/
theorem nativeTubeRestrictionL2_inner (K : Representative) (nu : ℝ) {R : ℝ}
    (hR : R ≤ innerRadius K) (u v : H K nu) :
    ⟪u, nativeTubeRestrictionL2 K nu hR v⟫_ℝ =
      ∫ p in complementTubeBall K R, ⟪u p, v p⟫_ℝ ∂patchedConeMeasure K nu := by
  rw [L2.inner_def, ← integral_indicator (tube_measurable K hR)]
  apply integral_congr_ae
  filter_upwards [nativeTubeRestrictionL2_ae K nu hR v] with p hp
  rw [hp]
  by_cases hm : p ∈ complementTubeBall K R
  · simp only [Set.indicator_of_mem hm]
  · simp only [Set.indicator_of_notMem hm, inner_zero_right]

/-- Degree-normalized adjoint followed by the actual cover lift is exactly
native tube restriction for every L2 vector, without a support assumption. -/
theorem nativeWholeSourceDescent_lift_eq_restriction
    (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (v : H K (n : ℝ)) :
    nativeWholeSourceDescent K hn ell z₀ b hR
      (wholeRegularCoverL2Map K hn ell z₀ b hR v) =
      nativeTubeRestrictionL2 K (n : ℝ) hR v := by
  apply ext_inner_left ℝ
  intro u
  rw [nativeWholeSourceDescent_apply, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, nativeTubeRestrictionL2_inner]
  have hi : ⟪wholeRegularCoverL2Map K hn ell z₀ b hR u,
      wholeRegularCoverL2Map K hn ell z₀ b hR v⟫_ℝ =
      (n : ℝ) * ∫ p in complementTubeBall K R, ⟪u p, v p⟫_ℝ ∂patchedConeMeasure K (n : ℝ) := by
    change ⟪(regularSourceL2Equiv K hR).symm (regularCoverL2Map K hn ell z₀ b hR u),
      (regularSourceL2Equiv K hR).symm (regularCoverL2Map K hn ell z₀ b hR v)⟫_ℝ = _
    rw [LinearIsometryEquiv.inner_map_map, regularCoverL2Map_inner]
  rw [hi, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hn : (n : ℝ) ≠ 0), one_mul]

end KnotHolonomy.Dots.Development.FixedConeBridge
