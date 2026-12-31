import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonConvolution
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonGradientOffSupport
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter
open scoped Topology MeasureTheory ContDiff ENNReal BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateWeakHarmonicLpUniqueness

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B374:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6f9297b9ce2a_B374_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B374" then
    IO.FS.withFile "B374_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"


private abbrev μ : Measure E4 := volume

private abbrev D (f : E4 → ℝ) (i : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ f x (basis i)

private abbrev Δ (f : E4 → ℝ) (x : E4) : ℝ :=
  ∑ i : Fin 4, D (D f i) i x

private abbrev kernelScale : ℝ := 1 / (4 * Real.pi ^ 2)
private abbrev Φ (x : E4) : ℝ := -kernelScale * (‖x‖ ^ 2)⁻¹
private abbrev potential (φ : E4 → ℝ) (x : E4) : ℝ := ∫ y : E4, Φ y * φ (x - y) ∂μ

private theorem point_zero_beyond {f : E4 → ℝ} {r : ℝ}
    (hSupport : tsupport f ⊆ Metric.closedBall (0 : E4) r) {x : E4} (hx : r < ‖x‖) :
    f x = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hm
  have hBall := hSupport hm
  rw [Metric.mem_closedBall, dist_zero_right] at hBall
  exact (not_le_of_gt hx) hBall

private theorem kernel_tail {φ : E4 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hCompact : HasCompactSupport φ) {r : ℝ} (hr : 0 < r)
    (hSupport : tsupport φ ⊆ Metric.closedBall (0 : E4) r) {x : E4} (hx : 2 * r ≤ ‖x‖) :
    |potential φ x| ≤ 4 * kernelScale * (∫ z : E4, |φ z| ∂μ) / ‖x‖ ^ 2 := by
  let c : ℝ := 4 * kernelScale / ‖x‖ ^ 2
  have hK : 0 ≤ kernelScale := by positivity
  have hxpos : 0 < ‖x‖ := (by positivity : (0 : ℝ) < 2 * r).trans_le hx
  have hPreserve : MeasurePreserving (fun y : E4 => x - y) μ μ := μ.measurePreserving_sub_left x
  have hEmb : MeasurableEmbedding (fun y : E4 => x - y) := measurableEmbedding_subLeft x
  have hAbs : Integrable (fun z : E4 => |φ z|) μ :=
    (hφ.continuous.integrable_of_hasCompactSupport hCompact).abs
  have hBound : Integrable (fun y : E4 => c * |φ (x - y)|) μ := by
    have hRefl : Integrable (fun y : E4 => |φ (x - y)|) μ :=
      (hPreserve.integrable_comp_emb hEmb).mpr hAbs
    exact hRefl.const_mul c
  have hPoint (y : E4) : ‖Φ y * φ (x - y)‖ ≤ c * |φ (x - y)| := by
    by_cases hφzero : φ (x - y) = 0
    · simp [hφzero]
    have hNorm : ‖x - y‖ ≤ r := by
      by_contra! hLt
      exact hφzero (point_zero_beyond hSupport hLt)
    have hTri := norm_add_le y (x - y)
    rw [show y + (x - y) = x by abel] at hTri
    have hHalf : ‖x‖ / 2 ≤ ‖y‖ := by linarith
    have hY : 0 < ‖y‖ := (half_pos hxpos).trans_le hHalf
    have hPow : (‖x‖ / 2) ^ 2 ≤ ‖y‖ ^ 2 :=
      (sq_le_sq₀ (by positivity) (norm_nonneg y)).mpr hHalf
    have hInv : (‖y‖ ^ 2)⁻¹ ≤ ((‖x‖ / 2) ^ 2)⁻¹ :=
      (inv_le_inv₀ (pow_pos hY _) (pow_pos (half_pos hxpos) _)).mpr hPow
    rw [Real.norm_eq_abs, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [Φ, abs_mul, abs_neg, abs_of_nonneg hK, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    calc
      _ ≤ kernelScale * ((‖x‖ / 2) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hInv hK
      _ = c := by
        unfold c
        field_simp [hxpos.ne']
        ring
  have hIntegral :
      (∫ y : E4, |φ (x - y)| ∂μ) = ∫ z : E4, |φ z| ∂μ :=
    hPreserve.integral_comp hEmb (fun z : E4 => |φ z|)
  calc
    _ ≤ ∫ y : E4, c * |φ (x - y)| ∂μ := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le hBound (Eventually.of_forall hPoint)
    _ = _ := by rw [integral_const_mul, hIntegral]; unfold c; ring

private theorem actual_potential_readouts (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hCompact : HasCompactSupport φ) :
    ∃ r M₀ M₁ : ℝ, 0 < r ∧ 0 ≤ M₀ ∧ 0 ≤ M₁ ∧
      tsupport φ ⊆ Metric.closedBall (0 : E4) r ∧ ContDiff ℝ ∞ (potential φ) ∧
      (∀ x, Δ (potential φ) x = φ x) ∧
      (∀ x : E4, 2 * r ≤ ‖x‖ → |potential φ x| ≤ M₀ / ‖x‖ ^ 2) ∧
      ∀ (x : E4), 2 * r ≤ ‖x‖ → ∀ i : Fin 4, |D (potential φ) i x| ≤ M₁ / ‖x‖ ^ 3 := by
  obtain ⟨r, hr, hSupport⟩ := hCompact.isBounded.subset_closedBall_lt 0 (0 : E4)
  let mass : ℝ := ∫ z : E4, |φ z| ∂μ
  have hMass : 0 ≤ mass := integral_nonneg (fun _ => abs_nonneg _)
  have hNewton :=
    KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonConvolution.actual_newton_convolution_smooth_and_solves_laplacian
      φ hφ hCompact
  have hGradient :=
    KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonGradientOffSupport.original_newton_gradient_convolution_off_support
      φ hφ hCompact
  refine ⟨r, 4 * kernelScale * mass, (8 / (2 * Real.pi ^ 2)) * mass, hr, ?_, ?_,
    hSupport, hNewton.1, fun x => (hNewton.2 x).2.2.2, ?_, ?_⟩
  · positivity
  · positivity
  · exact fun x hx => kernel_tail hφ hCompact hr hSupport hx
  · exact hGradient.2 r hr hSupport

run_cmd recordBoundary "ACTUAL_NEWTON_INVERSE_AND_BOTH_FAR_FIELD_BOUNDS_END"


private abbrev bump : ContDiffBump (0 : E4) := ⟨1, 2, by norm_num, by norm_num⟩
private abbrev cut (R : ℝ) (x : E4) : ℝ := bump (R⁻¹ • x)
private abbrev cutProduct (u : E4 → ℝ) (R : ℝ) (x : E4) : ℝ := cut R x * u x

private theorem D_smooth {u : E4 → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin 4) :
    ContDiff ℝ ∞ (D u i) :=
  (ContinuousLinearMap.apply ℝ ℝ (basis i)).contDiff.comp (hu.fderiv_right (by simp))

private theorem D_compact {u : E4 → ℝ} (hu : HasCompactSupport u) (i : Fin 4) :
    HasCompactSupport (D u i) :=
  HasCompactSupport.fderiv_apply ℝ hu (basis i)

private theorem cut_smooth (R : ℝ) : ContDiff ℝ ∞ (cut R) :=
  bump.contDiff.comp (contDiff_id.const_smul R⁻¹)

private theorem cutProduct_smooth {u : E4 → ℝ} (hu : ContDiff ℝ ∞ u) (R : ℝ) :
    ContDiff ℝ ∞ (cutProduct u R) :=
  (cut_smooth R).mul hu

private theorem cutProduct_compact (u : E4 → ℝ) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (cutProduct u R) :=
  (bump.hasCompactSupport.comp_smul (inv_ne_zero hR.ne')).mul_right

private theorem scaled_norm {R : ℝ} (hR : 0 < R) (x : E4) :
    ‖R⁻¹ • x‖ = ‖x‖ / R := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div]

private theorem cutProduct_eq_near_inside (u : E4 → ℝ) {R : ℝ} (hR : 0 < R) {x : E4}
    (hx : ‖x‖ < R) : cutProduct u R =ᶠ[𝓝 x] u := by
  have hBall : R⁻¹ • x ∈ Metric.ball (0 : E4) bump.rIn := by
    rw [Metric.mem_ball, dist_zero_right, scaled_norm hR]
    exact (div_lt_iff₀ hR).mpr (by simpa only [one_mul] using hx)
  have hMap : Continuous (fun y : E4 => R⁻¹ • y) := continuous_id.const_smul R⁻¹
  have hNear := hMap.continuousAt.tendsto.eventually (bump.eventuallyEq_one_of_mem_ball hBall)
  filter_upwards [hNear] with y hy
  have hOne : cut R y = 1 := hy
  change cut R y * u y = u y
  rw [hOne, one_mul]

private theorem cutProduct_eq_near_outside (u : E4 → ℝ) {R : ℝ} (hR : 0 < R) {x : E4}
    (hx : 2 * R < ‖x‖) : cutProduct u R =ᶠ[𝓝 x] (0 : E4 → ℝ) := by
  have hOutside : R⁻¹ • x ∉ tsupport (bump : E4 → ℝ) := by
    rw [bump.tsupport_eq, Metric.mem_closedBall, dist_zero_right, scaled_norm hR]
    exact not_le_of_gt ((lt_div_iff₀ hR).mpr hx)
  have hEv : ∀ᶠ y : E4 in 𝓝 (R⁻¹ • x), y ∈ (tsupport (bump : E4 → ℝ))ᶜ :=
    (isClosed_tsupport _).isOpen_compl.mem_nhds hOutside
  have hMap : Continuous (fun y : E4 => R⁻¹ • y) := continuous_id.const_smul R⁻¹
  filter_upwards [hMap.continuousAt.tendsto.eventually hEv] with y hy
  have hZero : (bump : E4 → ℝ) (R⁻¹ • y) = 0 := image_eq_zero_of_notMem_tsupport hy
  have hCutZero : cut R y = 0 := hZero
  change cut R y * u y = 0
  rw [hCutZero, zero_mul]

private theorem laplacian_at_eventuallyEq {u v : E4 → ℝ} {x : E4}
    (h : u =ᶠ[𝓝 x] v) : Δ u x = Δ v x := by
  apply Finset.sum_congr rfl
  intro i _
  have hFirst : D u i =ᶠ[𝓝 x] D v i := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    exact congrArg (fun A : E4 →L[ℝ] ℝ => A (basis i)) hy
  exact congrArg (fun A : E4 →L[ℝ] ℝ => A (basis i)) hFirst.fderiv_eq

private theorem D_scaled {u : E4 → ℝ} (hu : ContDiff ℝ ∞ u)
    (c : ℝ) (i : Fin 4) (x : E4) :
    D (fun y : E4 => u (c • y)) i x = c * D u i (c • x) := by
  have hMap : HasFDerivAt (fun y : E4 => c • y)
      (c • ContinuousLinearMap.id ℝ E4) x := (hasFDerivAt_id x).const_smul c
  have hComp := ((hu.differentiable (by simp) (c • x)).hasFDerivAt).comp x hMap
  change fderiv ℝ (fun y : E4 => u (c • y)) x (basis i) = _
  change HasFDerivAt (fun y : E4 => u (c • y)) _ x at hComp
  rw [hComp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul, D]

private theorem D_cut_twice (R : ℝ) (i : Fin 4) (x : E4) :
    D (D (cut R) i) i x = R⁻¹ * R⁻¹ * D (D (bump : E4 → ℝ) i) i (R⁻¹ • x) := by
  have hFirst : D (cut R) i = fun y : E4 => R⁻¹ * D (bump : E4 → ℝ) i (R⁻¹ • y) :=
    funext (D_scaled bump.contDiff R⁻¹ i)
  have hD : ContDiff ℝ ∞ (D (bump : E4 → ℝ) i) := D_smooth bump.contDiff i
  have hComp : ContDiff ℝ ∞ (fun y : E4 => D (bump : E4 → ℝ) i (R⁻¹ • y)) :=
    hD.comp (contDiff_id.const_smul R⁻¹)
  rw [hFirst]
  change fderiv ℝ (fun y : E4 => R⁻¹ • D (bump : E4 → ℝ) i (R⁻¹ • y)) x (basis i) = _
  rw [fderiv_fun_const_smul (hComp.differentiable (by simp) x) R⁻¹, smul_apply, smul_eq_mul]
  change R⁻¹ * D (fun y : E4 => D (bump : E4 → ℝ) i (R⁻¹ • y)) i x = _
  rw [D_scaled hD]
  ring

private theorem uniform_compact_bound (F : Fin 4 → E4 → ℝ)
    (hC : ∀ i, Continuous (F i)) (hK : ∀ i, HasCompactSupport (F i)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (i : Fin 4) (x : E4), |F i x| ≤ B := by
  have hBound (i : Fin 4) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : E4, |F i x| ≤ B := by
    obtain ⟨B, hB⟩ := (hK i).exists_bound_of_continuous (hC i)
    exact ⟨B, (norm_nonneg _).trans (hB (0 : E4)),
      fun x => by simpa only [Real.norm_eq_abs] using hB x⟩
  choose B hB₀ hB using hBound
  refine ⟨∑ i : Fin 4, B i, Finset.sum_nonneg fun i _ => hB₀ i, ?_⟩
  intro i x
  exact (hB i x).trans (Finset.single_le_sum (fun j _ => hB₀ j) (Finset.mem_univ i))

private theorem cut_jet_bounds :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ ∀ (R : ℝ), 0 < R →
      ∀ (i : Fin 4) (x : E4),
        |D (cut R) i x| ≤ B₁ / R ∧ |D (D (cut R) i) i x| ≤ B₂ / R ^ 2 := by
  obtain ⟨B₁, hB₁, hFirst⟩ := uniform_compact_bound (D (bump : E4 → ℝ))
    (fun i => (D_smooth bump.contDiff i).continuous) (D_compact bump.hasCompactSupport)
  obtain ⟨B₂, hB₂, hSecond⟩ := uniform_compact_bound
    (fun i => D (D (bump : E4 → ℝ) i) i)
    (fun i => (D_smooth (D_smooth bump.contDiff i) i).continuous)
    (fun i => D_compact (D_compact bump.hasCompactSupport i) i)
  refine ⟨B₁, B₂, hB₁, hB₂, fun R hR i x => ?_⟩
  have hRInv : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
  constructor
  · change |D (fun y : E4 => bump (R⁻¹ • y)) i x| ≤ _
    rw [D_scaled bump.contDiff, abs_mul, abs_of_nonneg hRInv, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hFirst i (R⁻¹ • x)) hRInv
  · rw [D_cut_twice, abs_mul, abs_of_nonneg (mul_nonneg hRInv hRInv), div_eq_inv_mul,
      ← inv_pow, pow_two]
    exact mul_le_mul_of_nonneg_left (hSecond i (R⁻¹ • x)) (mul_nonneg hRInv hRInv)

run_cmd recordBoundary "ACTUAL_SCALED_CUTOFF_FIRST_SECOND_JET_END"


private theorem D_mul {f g : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin 4) (x : E4) :
    D (fun y => f y * g y) i x = f x * D g i x + g x * D f i x := by
  unfold D
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp only [add_apply, smul_apply, smul_eq_mul]

private theorem D_add {f g : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin 4) (x : E4) :
    D (fun y => f y + g y) i x = D f i x + D g i x := by
  unfold D
  rw [fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

private theorem D_mul_twice {f g : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin 4) (x : E4) :
    D (D (fun y => f y * g y) i) i x =
      f x * D (D g i) i x + (2 * D f i x * D g i x + g x * D (D f i) i x) := by
  rw [show D (fun y => f y * g y) i =
      (fun y => f y * D g i y + g y * D f i y) from funext (D_mul hf hg i),
    D_add (hf.mul (D_smooth hg i)) (hg.mul (D_smooth hf i)),
    D_mul hf (D_smooth hg i), D_mul hg (D_smooth hf i)]
  ring

private theorem cutProduct_laplacian {u : E4 → ℝ} (hu : ContDiff ℝ ∞ u) (R : ℝ) (x : E4) :
    Δ (cutProduct u R) x = cut R x * Δ u x +
      ∑ i : Fin 4, (2 * D (cut R) i x * D u i x + u x * D (D (cut R) i) i x) := by
  unfold Δ
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => D_mul_twice (cut_smooth R) hu i x)

private abbrev error (u φ : E4 → ℝ) (R : ℝ) (x : E4) : ℝ :=
  Δ (cutProduct u R) x - φ x

private theorem actual_annular_error {u φ : E4 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hEq : ∀ x, Δ u x = φ x) {r M₀ M₁ : ℝ} (hr : 0 < r)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hSupp : tsupport φ ⊆ Metric.closedBall (0 : E4) r)
    (hTail₀ : ∀ x : E4, 2 * r ≤ ‖x‖ → |u x| ≤ M₀ / ‖x‖ ^ 2)
    (hTail₁ : ∀ x : E4, 2 * r ≤ ‖x‖ → ∀ i : Fin 4, |D u i x| ≤ M₁ / ‖x‖ ^ 3) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (R : ℝ), 1 ≤ R → 2 * r ≤ R →
      (∀ x : E4, |error u φ R x| ≤ M / R ^ 4) ∧
      (∀ x : E4, 2 * R < ‖x‖ → error u φ R x = 0) := by
  obtain ⟨B₁, B₂, hB₁, hB₂, hCut⟩ := cut_jet_bounds
  let M := 4 * (2 * B₁ * M₁ + M₀ * B₂)
  have hM : 0 ≤ M := by positivity
  refine ⟨M, hM, ?_⟩
  intro R hLarge hFar
  have hR : 0 < R := zero_lt_one.trans_le hLarge
  have hZero (x : E4) (hx : 2 * R < ‖x‖) : error u φ R x = 0 := by
    have hLoc := laplacian_at_eventuallyEq (cutProduct_eq_near_outside u hR hx)
    have hPhi : φ x = 0 := point_zero_beyond hSupp (by linarith)
    change Δ (cutProduct u R) x - φ x = 0
    rw [hLoc, hPhi]
    have hDZero (i : Fin 4) : D (0 : E4 → ℝ) i = (0 : E4 → ℝ) := by
      funext y
      change fderiv ℝ (fun _ : E4 => (0 : ℝ)) y (basis i) = 0
      simp
    simp [Δ, hDZero]
  refine ⟨?_, hZero⟩
  intro x
  by_cases hInner : ‖x‖ < R
  · have hLoc := laplacian_at_eventuallyEq (cutProduct_eq_near_inside u hR hInner)
    simp only [error, hLoc, hEq x, sub_self, abs_zero]
    positivity
  have hLower : R ≤ ‖x‖ := le_of_not_gt hInner
  have hxFar := hFar.trans hLower
  have hPhi : φ x = 0 := point_zero_beyond hSupp (by linarith)
  have hValue : |u x| ≤ M₀ / R ^ 2 :=
    (hTail₀ x hxFar).trans <| div_le_div_of_nonneg_left hM₀ (pow_pos hR _)
      (pow_le_pow_left₀ hR.le hLower 2)
  have hGrad (i : Fin 4) : |D u i x| ≤ M₁ / R ^ 3 :=
    (hTail₁ x hxFar i).trans <| div_le_div_of_nonneg_left hM₁ (pow_pos hR _)
      (pow_le_pow_left₀ hR.le hLower 3)
  have hExact : error u φ R x =
      ∑ i : Fin 4, (2 * D (cut R) i x * D u i x + u x * D (D (cut R) i) i x) := by
    simp only [error, cutProduct_laplacian hu, hEq x, hPhi, mul_zero, zero_add, sub_zero]
  rw [hExact]
  calc
    _ ≤ ∑ i : Fin 4, |2 * D (cut R) i x * D u i x + u x * D (D (cut R) i) i x| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le Finset.univ (fun i : Fin 4 =>
          2 * D (cut R) i x * D u i x + u x * D (D (cut R) i) i x))
    _ ≤ ∑ _i : Fin 4, (2 * (B₁ / R) * (M₁ / R ^ 3) + (M₀ / R ^ 2) * (B₂ / R ^ 2)) := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨hOnce, hTwice⟩ := hCut R hR i x
      apply (abs_add_le _ _).trans
      simp only [abs_mul, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num)]
      refine add_le_add ?_ ?_
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hOnce (by norm_num))
          (hGrad i) (abs_nonneg _) (by positivity)
      · exact mul_le_mul hValue hTwice (abs_nonneg _) (by positivity)
    _ = _ := by
      norm_num [Finset.sum_const, nsmul_eq_mul, M]
      field_simp [hR.ne']

run_cmd recordBoundary "ORIGINAL_TEST_LAPLACIAN_WITH_COMPACT_R_MINUS_FOUR_ERROR_END"


private theorem absolute_le_threshold_and_power (p t a : ℝ) (hp : 1 < p) (ht : 0 < t) :
    |a| ≤ t + (t ^ (p - 1))⁻¹ * |a| ^ p := by
  have hp₁ : 0 < p - 1 := sub_pos.mpr hp
  have hT : 0 < t ^ (p - 1) := Real.rpow_pos_of_pos ht _
  by_cases ha : |a| ≤ t
  · exact ha.trans (le_add_of_nonneg_right
      (mul_nonneg (inv_nonneg.mpr hT.le) (Real.rpow_nonneg (abs_nonneg _) _)))
  have ha' : t < |a| := lt_of_not_ge ha
  have hPower : t ^ (p - 1) ≤ |a| ^ (p - 1) :=
    Real.rpow_le_rpow ht.le ha'.le hp₁.le
  have hProd : |a| * |a| ^ (p - 1) = |a| ^ p := by
    calc
      _ = |a| ^ (1 : ℝ) * |a| ^ (p - 1) := by rw [Real.rpow_one]
      _ = |a| ^ (1 + (p - 1)) := (Real.rpow_add (ht.trans ha') _ _).symm
      _ = _ := by rw [show 1 + (p - 1) = p by ring]
  have hOne : |a| ≤ (t ^ (p - 1))⁻¹ * |a| ^ p := by
    rw [inv_mul_eq_div, le_div_iff₀ hT, ← hProd]
    exact mul_le_mul_of_nonneg_left hPower (abs_nonneg _)
  exact hOne.trans (le_add_of_nonneg_left ht.le)

private abbrev growthConstant (M : ℝ) : ℝ :=
  16 * M * μ.real (Metric.ball (0 : E4) 1)

private theorem compact_error_integral_bound {h e : E4 → ℝ} {p t M R : ℝ}
    (hp : 1 < p) (ht : 0 < t) (hM : 0 ≤ M) (hR : 0 < R)
    (hPower : Integrable (fun x : E4 => |h x| ^ p) μ)
    (he : ∀ x : E4, |e x| ≤ M / R ^ 4)
    (hZero : ∀ x : E4, 2 * R < ‖x‖ → e x = 0) :
    ‖∫ x : E4, h x * e x ∂μ‖ ≤
      t * growthConstant M +
        ((t ^ (p - 1))⁻¹ * (M / R ^ 4)) * (∫ x : E4, |h x| ^ p ∂μ) := by
  let ball := Metric.closedBall (0 : E4) (2 * R)
  let C := M / R ^ 4
  let c := (t ^ (p - 1))⁻¹
  let F := ball.indicator (fun _ : E4 => t * C)
  let P := fun x : E4 => (c * C) * |h x| ^ p
  have hBall : MeasurableSet ball := Metric.isClosed_closedBall.measurableSet
  have hBallFin : μ ball ≠ ⊤ := (isCompact_closedBall (0 : E4) (2 * R)).measure_lt_top.ne
  have hC : 0 ≤ C := by positivity
  have hc : 0 ≤ c := inv_nonneg.mpr (Real.rpow_nonneg ht.le _)
  have hF : Integrable F μ := (integrable_indicator_iff hBall).mpr (integrableOn_const hBallFin)
  have hP : Integrable P μ := hPower.const_mul (c * C)
  have hPoint (x : E4) : ‖h x * e x‖ ≤ F x + P x := by
    by_cases hx : x ∈ ball
    · rw [Real.norm_eq_abs, abs_mul, show F x = t * C from indicator_of_mem hx _]
      calc
        _ ≤ (t + c * |h x| ^ p) * C := mul_le_mul
          (absolute_le_threshold_and_power p t (h x) hp ht) (he x) (abs_nonneg _) (by positivity)
        _ = _ := by unfold P; ring
    · have hxOver : 2 * R < ‖x‖ := by
        apply lt_of_not_ge
        intro hle
        exact hx (by simpa only [ball, Metric.mem_closedBall, dist_zero_right] using hle)
      rw [hZero x hxOver, mul_zero, norm_zero, show F x = 0 from indicator_of_notMem hx _, zero_add]
      exact mul_nonneg (mul_nonneg hc hC) (Real.rpow_nonneg (abs_nonneg _) _)
  have hGrowth : μ.real ball = (2 * R) ^ 4 * μ.real (Metric.ball (0 : E4) 1) := by
    simpa only [ball, finrank_euclideanSpace_fin] using
      Measure.addHaar_real_closedBall μ (0 : E4) (r := 2 * R) (by positivity)
  have hFIntegral : (∫ x : E4, F x ∂μ) = t * growthConstant M := by
    change (∫ x : E4, ball.indicator (fun _ : E4 => t * C) x ∂μ) = _
    rw [integral_indicator_const _ hBall, smul_eq_mul, hGrowth]
    unfold C growthConstant
    field_simp [hR.ne']
    ring
  calc
    _ ≤ ∫ x : E4, F x + P x ∂μ :=
      norm_integral_le_of_norm_le (hF.add hP) (Eventually.of_forall hPoint)
    _ = _ := by rw [integral_add hF hP, hFIntegral]; unfold P; rw [integral_const_mul]

run_cmd recordBoundary "ACTUAL_ORIGINAL_BALL_GROWTH_AND_INTEGRATED_R_MINUS_FOUR_BOUND_END"

private theorem radius_tendsto_atTop (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => a + (n : ℝ)) atTop atTop := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact tendsto_atTop_mono (fun n => le_add_of_nonneg_left ha) hNat

private theorem weak_test_integral_zero {h : E4 → ℝ} {p : ℝ} (hp : 1 < p)
    (hLocal : LocallyIntegrable h μ)
    (hPower : Integrable (fun x : E4 => |h x| ^ p) μ)
    (hWeak : ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Integrable (fun x : E4 => h x * Δ ψ x) μ ∧ (∫ x : E4, h x * Δ ψ x ∂μ) = 0)
    (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφComp : HasCompactSupport φ) :
    (∫ x : E4, h x * φ x ∂μ) = 0 := by
  obtain ⟨r, M₀, M₁, hr, hM₀, hM₁, hSupp, hu, hSolves, hTail₀, hTail₁⟩ :=
    actual_potential_readouts φ hφ hφComp
  obtain ⟨M, hM, hErr⟩ := actual_annular_error hu hSolves hr hM₀ hM₁ hSupp hTail₀ hTail₁
  let u := potential φ
  let a := max (2 * r) 1
  let R (n : ℕ) := a + (n : ℝ)
  have hRLower (n : ℕ) : 1 ≤ R n :=
    (le_max_right (2 * r) (1 : ℝ)).trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have hRSupport (n : ℕ) : 2 * r ≤ R n :=
    (le_max_left (2 * r) (1 : ℝ)).trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have hRPos (n : ℕ) : 0 < R n := zero_lt_one.trans_le (hRLower n)
  have hPhiInt : Integrable (fun x : E4 => h x * φ x) μ :=
    hLocal.integrable_smul_right_of_hasCompactSupport hφ.continuous hφComp
  let J := ∫ x : E4, h x * φ x ∂μ
  have hCompare (n : ℕ) : J = -(∫ x : E4, h x * error u φ (R n) x ∂μ) := by
    obtain ⟨hProdInt, hProdZero⟩ := hWeak (cutProduct u (R n))
      (cutProduct_smooth hu (R n)) (cutProduct_compact u (hRPos n))
    have he : (∫ x : E4, h x * error u φ (R n) x ∂μ) =
        (∫ x : E4, h x * Δ (cutProduct u (R n)) x ∂μ) - J := by
      simp only [error, mul_sub]
      exact integral_sub hProdInt hPhiInt
    rw [he, hProdZero, zero_sub, neg_neg]
  have hFixedThreshold (t : ℝ) (ht : 0 < t) : |J| ≤ t * growthConstant M := by
    let P := ∫ x : E4, |h x| ^ p ∂μ
    let C := (t ^ (p - 1))⁻¹
    have hStep (n : ℕ) : |J| ≤
        t * growthConstant M + (C * (M / R n ^ 4)) * P := by
      obtain ⟨hB, hZ⟩ := hErr (R n) (hRLower n) (hRSupport n)
      rw [hCompare n, abs_neg, ← Real.norm_eq_abs]
      exact compact_error_integral_bound hp ht hM (hRPos n) hPower hB hZ
    have hInv : Tendsto (fun n : ℕ => (R n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (radius_tendsto_atTop a (zero_le_one.trans (le_max_right _ _)))
    have hInvPow : Tendsto (fun n : ℕ => (R n ^ 4)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa only [inv_pow, zero_pow (by decide : (4 : ℕ) ≠ 0)] using hInv.pow 4
    have hScaled : Tendsto (fun n : ℕ => C * (M / R n ^ 4) * P) atTop (𝓝 (0 : ℝ)) := by
      simpa only [div_eq_mul_inv, mul_zero, zero_mul] using
        ((tendsto_const_nhds (x := C)).mul ((tendsto_const_nhds (x := M)).mul hInvPow)).mul
          (tendsto_const_nhds (x := P))
    have hLimit : Tendsto (fun n : ℕ => t * growthConstant M + C * (M / R n ^ 4) * P)
        atTop (𝓝 (t * growthConstant M)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := t * growthConstant M)).add hScaled
    exact ge_of_tendsto' hLimit hStep
  let t (n : ℕ) := (1 + (n : ℝ))⁻¹
  have ht (n : ℕ) : 0 < t n := inv_pos.mpr (by positivity)
  have hT : Tendsto t atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (radius_tendsto_atTop 1 zero_le_one)
  have hTZero : Tendsto (fun n : ℕ => t n * growthConstant M) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using hT.mul (tendsto_const_nhds (x := growthConstant M))
  exact abs_eq_zero.mp ((ge_of_tendsto' hTZero (fun n => hFixedThreshold (t n) (ht n))).antisymm
    (abs_nonneg J))

run_cmd recordBoundary "ACTUAL_TEST_PAIRING_VANISHES_WITHOUT_HARMONIC_REGULARITY_END"

theorem original_four_coordinate_weak_harmonic_lp_vanishes :
    let μ : Measure E4 := volume;
      let D := fun (w : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ w x (basis i);
      let Δ := fun (w : E4 → ℝ) (x : E4) => ∑ i : Fin 4, D (D w i) i x;
      ∀ (p : ℝ), 1 < p → ∀ h : E4 → ℝ, MemLp h (ENNReal.ofReal p) μ →
        (∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          Integrable (fun x : E4 => h x * Δ φ x) μ ∧ (∫ x : E4, h x * Δ φ x ∂μ) = 0) →
        h =ᵐ[μ] (0 : E4 → ℝ) := by
  intro μ D Δ p hp h hh hWeak
  have hp₀ : 0 < p := by linarith
  have hpE : (1 : ENNReal) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_le_ofReal hp.le)
  have hLocal := hh.locallyIntegrable hpE
  have hPower : Integrable (fun x : E4 => |h x| ^ p) μ := by
    have h := hh.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp₀.le] using h
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hLocal
  intro φ hφ hφComp
  simpa only [smul_eq_mul, mul_comm (φ _) (h _)] using
    weak_test_integral_zero hp hLocal hPower hWeak φ hφ hφComp

run_cmd recordBoundary "ORIGINAL_WHOLE_WEAK_HARMONIC_LP_UNIQUENESS_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateWeakHarmonicLpUniqueness
