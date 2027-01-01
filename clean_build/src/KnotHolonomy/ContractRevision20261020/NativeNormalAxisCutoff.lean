import KnotHolonomy.ContractRevision20261020.NativeNormalCoverAlmostEverywhere
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Actual smooth cutoffs around the original codimension-two normal axis.
Their normal scale is the literal Euclidean normalProjection. The cutoff
is zero in a genuine tube, one outside twice that tube, bounded between
zero and one, and has derivative bounded by one fixed constant divided by
the radius. No extension of a translated tensor across the axis is assumed.
-/
noncomputable section
set_option autoImplicit false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.NativeNormalAxisCutoff
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

def nativeNormalAxisBaseBump : ContDiffBump (0 : Model 2) :=
  ⟨1,2,zero_lt_one,one_lt_two⟩

def nativeNormalAxisCutoff (r : ℝ) (z : Model 4) : ℝ :=
  1 - nativeNormalAxisBaseBump (r⁻¹ • ASDGeometry.normalProjection z)

theorem nativeNormalAxisCutoff_contDiff (r : ℝ) :
    ContDiff ℝ ∞ (nativeNormalAxisCutoff r) := by
  exact contDiff_const.sub (nativeNormalAxisBaseBump.contDiff.comp
    (ASDGeometry.normalProjection.contDiff.const_smul r⁻¹))

theorem nativeNormalAxisCutoff_bounds (r : ℝ) (z : Model 4) :
    0 ≤ nativeNormalAxisCutoff r z ∧ nativeNormalAxisCutoff r z ≤ 1 := by
  have h0 := nativeNormalAxisBaseBump.nonneg (x := r⁻¹ • ASDGeometry.normalProjection z)
  have h1 := nativeNormalAxisBaseBump.le_one (x := r⁻¹ • ASDGeometry.normalProjection z)
  dsimp only [nativeNormalAxisCutoff]
  constructor <;> linarith

theorem nativeNormalAxisCutoff_zero (r : ℝ) (hr : 0 < r) (z : Model 4)
    (hz : ‖ASDGeometry.normalProjection z‖ ≤ r) : nativeNormalAxisCutoff r z = 0 := by
  have hnorm : ‖r⁻¹ • ASDGeometry.normalProjection z‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr]
    simpa only [div_eq_mul_inv,mul_comm] using (div_le_one hr).mpr hz
  have hb := nativeNormalAxisBaseBump.one_of_mem_closedBall (x := r⁻¹ • ASDGeometry.normalProjection z)
    (by simpa only [Metric.mem_closedBall,dist_zero_right,nativeNormalAxisBaseBump] using hnorm)
  simp only [nativeNormalAxisCutoff,hb,sub_self]

theorem nativeNormalAxisCutoff_one (r : ℝ) (hr : 0 < r) (z : Model 4)
    (hz : 2 * r ≤ ‖ASDGeometry.normalProjection z‖) : nativeNormalAxisCutoff r z = 1 := by
  have hnorm : 2 ≤ ‖r⁻¹ • ASDGeometry.normalProjection z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr]
    simpa only [div_eq_mul_inv,mul_comm] using (le_div_iff₀ hr).mpr hz
  have hb := nativeNormalAxisBaseBump.zero_of_le_dist (x := r⁻¹ • ASDGeometry.normalProjection z)
    (by simpa only [dist_zero_right,nativeNormalAxisBaseBump] using hnorm)
  simp only [nativeNormalAxisCutoff,hb,sub_zero]

/-- The zero tube is a genuine neighborhood of each point on the SAME
normal axis; products with arbitrary axis values vanish there. -/
theorem nativeNormalAxisCutoff_eventually_zero (r : ℝ) (hr : 0 < r) (z : Model 4)
    (hz : ASDGeometry.normalProjection z = 0) :
    nativeNormalAxisCutoff r =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
  have h : ∀ᶠ y in 𝓝 z, ‖ASDGeometry.normalProjection y‖ < r :=
    (ASDGeometry.normalProjection.continuous.norm.continuousAt.eventually
      (gt_mem_nhds (by simpa only [hz,norm_zero] using hr)))
  filter_upwards [h] with y hy
  exact nativeNormalAxisCutoff_zero r hr y hy.le

/-- Multiplication by the real tube cutoff makes a function smooth
through the axis using only its actual off-axis local smoothness. -/
theorem nativeNormalAxisCutoff_product_contDiffOn
    (r : ℝ) (hr : 0 < r) (U : Set (Model 4)) (f : Model 4 → ℝ)
    (hf : ∀ z ∈ U, ASDGeometry.normalProjection z ≠ 0 → ContDiffAt ℝ ∞ f z) :
    ContDiffOn ℝ ∞ (fun z => nativeNormalAxisCutoff r z * f z) U := by
  intro z hz
  by_cases hn : ASDGeometry.normalProjection z = 0
  · apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [nativeNormalAxisCutoff_eventually_zero r hr z hn] with y hy
    simp only [hy,zero_mul]
  · exact ((nativeNormalAxisCutoff_contDiff r).contDiffAt.mul (hf z hz hn)).contDiffWithinAt

/-- The uniform derivative coefficient depends only on the one fixed
two-dimensional bump and the original normal projection. -/
theorem nativeNormalAxisCutoff_uniform_fderiv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ), 0 < r → ∀ z : Model 4,
      ‖fderiv ℝ (nativeNormalAxisCutoff r) z‖ ≤ C / r := by
  have hb : ContDiff ℝ ∞ (nativeNormalAxisBaseBump : Model 2 → ℝ) :=
    nativeNormalAxisBaseBump.contDiff
  have hs : HasCompactSupport (fderiv ℝ (nativeNormalAxisBaseBump : Model 2 → ℝ)) :=
    nativeNormalAxisBaseBump.hasCompactSupport.fderiv (𝕜 := ℝ)
  obtain ⟨L,hL⟩ := hs.exists_bound_of_continuous
    (hb.continuous_fderiv (by simp))
  let B := max 1 L
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hder (w : Model 2) : ‖fderiv ℝ (nativeNormalAxisBaseBump : Model 2 → ℝ) w‖ ≤ B :=
    (hL w).trans (le_max_right _ _)
  refine ⟨1 + B * ‖ASDGeometry.normalProjection‖,by positivity,?_⟩
  intro r hr z
  let S : Model 4 →L[ℝ] Model 2 := r⁻¹ • ASDGeometry.normalProjection
  have hcomp : fderiv ℝ (nativeNormalAxisCutoff r) z =
      -((fderiv ℝ (nativeNormalAxisBaseBump : Model 2 → ℝ) (S z)).comp S) := by
    change fderiv ℝ (fun y => 1 - nativeNormalAxisBaseBump (S y)) z = _
    rw [fderiv_const_sub]
    change -(fderiv ℝ ((nativeNormalAxisBaseBump : Model 2 → ℝ) ∘ S) z) = _
    rw [fderiv_comp z (hb.differentiable (by simp) (S z)) S.differentiableAt,S.fderiv]
  rw [hcomp,norm_neg]
  calc
    _ ≤ ‖fderiv ℝ (nativeNormalAxisBaseBump : Model 2 → ℝ) (S z)‖ * ‖S‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ B * ‖S‖ := mul_le_mul_of_nonneg_right (hder (S z)) (norm_nonneg _)
    _ = (B * ‖ASDGeometry.normalProjection‖) / r := by
      simp only [S,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr]
      ring
    _ ≤ (1 + B * ‖ASDGeometry.normalProjection‖) / r :=
      div_le_div_of_nonneg_right (by linarith) hr.le

/-- Away from the actual normal axis the SAME cutoff is eventually
exactly one along every positive radius sequence tending to zero. -/
theorem nativeNormalAxisCutoff_eventually_one
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hlim : Tendsto r atTop (𝓝 0))
    (z : Model 4) (hz : ASDGeometry.normalProjection z ≠ 0) :
    ∀ᶠ n in atTop, nativeNormalAxisCutoff (r n) z = 1 := by
  have hp : 0 < ‖ASDGeometry.normalProjection z‖ := norm_pos_iff.mpr hz
  have ht : Tendsto (fun n => 2 * r n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul hlim :
      Tendsto (fun n => (2 : ℝ) * r n) atTop (𝓝 ((2 : ℝ)*0)))
  filter_upwards [ht.eventually (gt_mem_nhds hp)] with n hn
  exact nativeNormalAxisCutoff_one (r n) (hr n) z hn.le

end KnotHolonomy.ContractRevision20261020.NativeNormalAxisCutoff
