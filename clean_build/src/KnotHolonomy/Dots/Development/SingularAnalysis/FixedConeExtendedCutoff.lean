import KnotHolonomy.Dots.Development.SingularAnalysis.NativeHessianScalarProduct
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCutoffWeightedLimit
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeCutoffL2

/-! Actual compact cutoff values for arbitrary smooth extended fields, with
convergence to every admitted L2 value in the unchanged fixed H. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration DiagonalCutoff ReferenceConnection

/-- The existing admissible logarithmic cutoff multiplies both actual native components. -/
def cutoffExtended (K : Representative) (u : SmoothExtended K) (n : ℕ) : SmoothExtended K :=
  smoothExtendedMultiply K (nativeCutoff K (nativeCutoffWidth K n))
    (nativeCutoff_contMDiff K (nativeCutoffWidth_pos K n)
      ((nativeCutoffWidth_small K n).trans (innerRadius_lt_outerRadius K)).le) u

theorem cutoffExtended_coordinates (K : Representative) (nu : ℝ) (z₀ : Circle)
    (u : SmoothExtended K) (n : ℕ) (p : Complement K) :
    fieldCoordinates K nu z₀ (smoothNativeField K (cutoffExtended K u n)) p =
      nativeCutoff K (nativeCutoffWidth K n) p • fieldCoordinates K nu z₀ (smoothNativeField K u) p :=
  smoothExtendedMultiply_coordinates K nu z₀ _ _ u p

/-- Each term really belongs to the compact native smooth core. -/
theorem cutoffExtended_compact (K : Representative) (nu : ℝ) (z₀ : Circle)
    (u : SmoothExtended K) (n : ℕ) :
    HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K (cutoffExtended K u n))) := by
  have hr : Real.exp (-2 * nativeCutoffWidth K n) ≤ Family.KnotTubularNeighborhood.tubeRadius K := by
    have he : Real.exp (-2 * nativeCutoffWidth K n) ≤ Real.exp (-nativeCutoffWidth K n) :=
      Real.exp_le_exp.mpr (by linarith [nativeCutoffWidth_pos K n])
    exact he.trans (((nativeCutoffWidth_small K n).trans
      ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K))).le)
  exact smoothExtendedMultiply_compact K nu z₀ _ _
    (nativeCutoff_hasCompactSupport K (nativeCutoffWidth_pos K n) hr) u

/-- The actual H value of each genuine compact approximation. -/
def cutoffExtendedH (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (u : SmoothExtended K) (n : ℕ) : H K nu :=
  toH K nu z₀ (smoothNativeField K (cutoffExtended K u n))
    (smoothNativeField_memL2 K hnu z₀ _ (cutoffExtended_compact K nu z₀ u n))

/-- Actual L2 quotient norm of the value error, using explicit a.e. representatives. -/
theorem cutoffExtendedH_error_norm_sq (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (u : SmoothExtended K) (hu : NativeMemL2 K nu z₀ (smoothNativeField K u)) (n : ℕ) :
    ‖cutoffExtendedH K hnu z₀ u n - toH K nu z₀ (smoothNativeField K u) hu‖^2 =
      ∫ p, nativeCutoffError K (nativeCutoffWidth K n) p ^ 2 *
        ‖fieldCoordinates K nu z₀ (smoothNativeField K u) p‖^2 ∂patchedConeMeasure K nu := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (cutoffExtendedH K hnu z₀ u n)
      (toH K nu z₀ (smoothNativeField K u) hu),
    toH_ae K nu z₀ (smoothNativeField K (cutoffExtended K u n))
      (smoothNativeField_memL2 K hnu z₀ _ (cutoffExtended_compact K nu z₀ u n)),
    toH_ae K nu z₀ (smoothNativeField K u) hu] with p hsub hcut hval
  change (cutoffExtendedH K hnu z₀ u n) p = _ at hcut
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hcut,hval,real_inner_self_eq_norm_sq,cutoffExtended_coordinates]
  rw [show nativeCutoff K (nativeCutoffWidth K n) p • fieldCoordinates K nu z₀ (smoothNativeField K u) p -
      fieldCoordinates K nu z₀ (smoothNativeField K u) p =
      (nativeCutoff K (nativeCutoffWidth K n) p - 1) • fieldCoordinates K nu z₀ (smoothNativeField K u) p
    by rw [sub_smul,one_smul],norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  unfold nativeCutoffError
  ring

/-- Genuine convergence in H for every smooth section with its actual L2 value proved. -/
theorem cutoffExtendedH_tendsto (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (u : SmoothExtended K) (hu : NativeMemL2 K nu z₀ (smoothNativeField K u)) :
    Tendsto (cutoffExtendedH K hnu z₀ u) atTop (𝓝 (toH K nu z₀ (smoothNativeField K u) hu)) := by
  have hw : Integrable (fun p => ‖fieldCoordinates K nu z₀ (smoothNativeField K u) p‖^2)
      (patchedConeMeasure K nu) := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs : Tendsto (fun n => ‖cutoffExtendedH K hnu z₀ u n - toH K nu z₀ (smoothNativeField K u) hu‖^2)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [cutoffExtendedH_error_norm_sq] using nativeCutoff_weighted_error_tendsto K nu _ hw
  have ht := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hs
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using ht

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
