import P013BoundaryHalfSpace4Dilation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open Set Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P013HalfSpace4

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

def normalizedRemainder (g : E → G) (L : E →L[ℝ] G) (x y : E) : G :=
  ‖y-x‖⁻¹ • (g y - g x - L (y-x))

theorem normalizedRemainder_tendsto (g : E → G) (L : E →L[ℝ] G)
    (s : Set E) (x : E) (h : HasFDerivWithinAt g L s x) :
    Tendsto (normalizedRemainder g L x) (𝓝[s] x) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [normalizedRemainder,norm_smul,Real.norm_eq_abs] using
    (hasFDerivWithinAt_iff_tendsto.mp h)

theorem normalizedRemainder_bound (g : E → G) (D : E → E →L[ℝ] G)
    (s : Set E) (hs : Convex ℝ s) (C : ℝ)
    (hD : ∀ y ∈ s, HasFDerivWithinAt g (D y) s y)
    (hBound : ∀ y ∈ s, ‖D y‖ ≤ C) (x y : E) (hx : x ∈ s) (hy : y ∈ s) :
    ‖normalizedRemainder g (D x) x y‖ ≤ 2 * C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hBound x hx)
  by_cases hxy : y = x
  · subst y
    simpa [normalizedRemainder] using (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hC)
  have hNorm : ‖y-x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hDiff := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hD hBound hs hx hy
  have hLinear : ‖D x (y-x)‖ ≤ C * ‖y-x‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hBound x hx) (norm_nonneg _))
  calc
    ‖normalizedRemainder g (D x) x y‖ =
        ‖y-x‖⁻¹ * ‖g y - g x - D x (y-x)‖ := by
      simp [normalizedRemainder,norm_smul,Real.norm_eq_abs]
    _ ≤ ‖y-x‖⁻¹ * (C * ‖y-x‖ + C * ‖y-x‖) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hDiff hLinear))
        (inv_nonneg.mpr (norm_nonneg _))
    _ = 2 * C := by field_simp; ring

theorem hasFDerivWithinAt_tsum_of_summable_bound [CompleteSpace G]
    (s : Set E) (hs : Convex ℝ s) (g : ℕ → E → G)
    (D : ℕ → E → E →L[ℝ] G) (C : ℕ → ℝ) (hC : Summable C)
    (hD : ∀ n, ∀ y ∈ s, HasFDerivWithinAt (g n) (D n y) s y)
    (hBound : ∀ n, ∀ y ∈ s, ‖D n y‖ ≤ C n)
    (hSum : ∀ y ∈ s, Summable fun n => g n y) (x : E) (hx : x ∈ s) :
    HasFDerivWithinAt (fun y => ∑' n, g n y) (∑' n, D n x) s x := by
  have hDSum : Summable fun n => D n x := hC.of_norm_bounded (fun n => hBound n x hx)
  have hRemainderSum (y : E) (hy : y ∈ s) :
      (∑' n, normalizedRemainder (g n) (D n x) x y) =
        normalizedRemainder (fun z => ∑' n, g n z) (∑' n, D n x) x y := by
    have hEval := HasSum.mapL ((ContinuousLinearMap.apply ℝ G) (y-x)) hDSum.hasSum
    exact (((hSum y hy).hasSum.sub (hSum x hx).hasSum).sub hEval).const_smul ‖y-x‖⁻¹ |>.tsum_eq
  have hTannery := tendsto_tsum_of_dominated_convergence (hC.const_smul (2:ℝ))
    (fun n => normalizedRemainder_tendsto (g n) (D n x) s x (hD n x hx))
    (by
      filter_upwards [self_mem_nhdsWithin] with y hy
      intro n
      exact normalizedRemainder_bound (g n) (D n) s hs (C n) (hD n) (hBound n) x y hx hy)
  have hLimit : Tendsto
      (normalizedRemainder (fun y => ∑' n, g n y) (∑' n, D n x) x)
      (𝓝[s] x) (𝓝 0) := by
    simpa only [tsum_zero] using hTannery.congr' (by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hRemainderSum y hy)
  apply hasFDerivWithinAt_iff_tendsto.mpr
  simpa [normalizedRemainder,norm_smul,Real.norm_eq_abs] using hLimit.norm

#print axioms hasFDerivWithinAt_tsum_of_summable_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P013HalfSpace4
