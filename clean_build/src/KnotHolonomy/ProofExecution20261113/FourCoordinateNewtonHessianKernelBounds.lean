import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianKernelBounds

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open Set
open scoped ContDiff
open scoped InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B298:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_537390623fa6_B298_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B298" then
    IO.FS.withFile "B298_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev normSquare (x : E4) : ℝ := ‖x‖ ^ 2
private abbrev normalizer : ℝ := 2 * Real.pi ^ 2
private abbrev delta (i j : Fin 4) : ℝ := if i = j then 1 else 0

private def kernel (i j : Fin 4) (x : E4) : ℝ :=
  delta i j / (normalizer * (normSquare x) ^ 2) -
    (4 * x i * x j) / (normalizer * (normSquare x) ^ 3)

private theorem normalizer_pos : 0 < normalizer :=
  mul_pos (by norm_num) (pow_pos Real.pi_pos 2)

private theorem normSquare_pos (x : E4) (hx : x ≠ 0) : 0 < normSquare x :=
  pow_pos (norm_pos_iff.mpr hx) 2

private theorem basis_unit (i : Fin 4) : ‖basis i‖ = 1 := by
  simp [basis, EuclideanSpace.single, PiLp.norm_single]

private theorem coordinate_abs_le_norm (x : E4) (i : Fin 4) : |x i| ≤ ‖x‖ := by
  have hi : inner ℝ x (basis i) = x i := by
    rw [basis, EuclideanSpace.inner_single_right]
    simp
  calc
    |x i| = ‖inner ℝ x (basis i)‖ := by rw [hi, Real.norm_eq_abs]
    _ ≤ ‖x‖ * ‖basis i‖ := norm_inner_le_norm (𝕜 := ℝ) _ _
    _ = ‖x‖ := by rw [basis_unit, mul_one]

private theorem coordinate_product_bound (x y : E4) (i j : Fin 4) :
    |x i * y j| ≤ ‖x‖ * ‖y‖ := by
  rw [abs_mul]
  exact mul_le_mul (coordinate_abs_le_norm x i) (coordinate_abs_le_norm y j)
    (abs_nonneg _) (norm_nonneg _)

private theorem delta_bound (i j : Fin 4) : |delta i j| ≤ 1 := by
  by_cases h : i = j <;> simp [delta, h]

private theorem abs_sub_bound (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

private theorem abs_div_bound {a b c : ℝ} (h : |a| ≤ b) (hc : 0 ≤ c) :
    |a / c| ≤ b / c := by
  rw [abs_div, abs_of_nonneg hc]
  exact div_le_div_of_nonneg_right h hc

private theorem kernel_smooth (i j : Fin 4) : ContDiffOn ℝ ∞ (kernel i j) ({0}ᶜ : Set E4) := by
  have hNorm : ContDiffOn ℝ ∞ normSquare ({0}ᶜ : Set E4) := (contDiff_norm_sq ℝ).contDiffOn
  have hDenominator (n : ℕ) : ContDiffOn ℝ ∞
      (fun x : E4 => normalizer * (normSquare x) ^ n) ({0}ᶜ : Set E4) :=
    contDiffOn_const.mul (hNorm.pow n)
  have hNonzero (n : ℕ) (x : E4) (hx : x ∈ ({0}ᶜ : Set E4)) :
      normalizer * (normSquare x) ^ n ≠ 0 := by
    have hx' : x ≠ 0 := by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hx
    exact mul_ne_zero normalizer_pos.ne' (pow_ne_zero n (normSquare_pos x hx').ne')
  have hCoord (k : Fin 4) : ContDiffOn ℝ ∞ (fun x : E4 => x k) ({0}ᶜ : Set E4) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) k).contDiff.contDiffOn
  have hNumerator : ContDiffOn ℝ ∞ (fun x : E4 => 4 * x i * x j) ({0}ᶜ : Set E4) :=
    (contDiffOn_const.mul (hCoord i)).mul (hCoord j)
  exact ((contDiffOn_const (c := delta i j)).div (hDenominator 2) (hNonzero 2)).sub
    (hNumerator.div (hDenominator 3) (hNonzero 3))

private theorem kernel_size (i j : Fin 4) (x : E4) (hx : x ≠ 0) :
    |kernel i j x| ≤ (5 / normalizer) / ‖x‖ ^ 4 := by
  have hR : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hQ : 0 < normSquare x := normSquare_pos x hx
  have hNum : |4 * x i * x j| ≤ 4 * ‖x‖ ^ 2 := by
    calc
      |4 * x i * x j| = 4 * |x i * x j| := by
        rw [mul_assoc, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (4 : ℝ))]
      _ ≤ 4 * (‖x‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (coordinate_product_bound x x i j) (by norm_num)
      _ = 4 * ‖x‖ ^ 2 := by ring
  have hDenom (n : ℕ) : 0 ≤ normalizer * (normSquare x) ^ n :=
    mul_nonneg normalizer_pos.le (pow_nonneg hQ.le n)
  unfold kernel
  calc
    _ ≤ |delta i j / (normalizer * (normSquare x) ^ 2)| +
        |(4 * x i * x j) / (normalizer * (normSquare x) ^ 3)| := abs_sub_bound _ _
    _ ≤ 1 / (normalizer * (normSquare x) ^ 2) +
        (4 * ‖x‖ ^ 2) / (normalizer * (normSquare x) ^ 3) :=
      add_le_add (abs_div_bound (delta_bound i j) (hDenom 2)) (abs_div_bound hNum (hDenom 3))
    _ = _ := by
      dsimp only [normalizer, normSquare]
      field_simp [Real.pi_ne_zero, hR.ne'] <;> ring

run_cmd recordBoundary "ACTUAL_HESSIAN_SMOOTHNESS_AND_SIZE_END"

private abbrev normSquareDerivative (x : E4) : E4 →L[ℝ] ℝ :=
  (2 : ℝ) • innerSL ℝ x

private theorem hasFDerivAt_normSquare (x : E4) :
    HasFDerivAt normSquare (normSquareDerivative x) x := by
  simpa only [normSquareDerivative, two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt


private theorem coordinate_projection_apply (v : E4) (i : Fin 4) :
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i v = v i := rfl

private theorem kernel_derivative (i j : Fin 4) (x v : E4) (hx : x ≠ 0) :
    fderiv ℝ (kernel i j) x v =
      (1 / normalizer) *
        ((-4 * delta i j * inner ℝ x v) / (normSquare x) ^ 3 -
          (4 * (v i * x j + x i * v j)) / (normSquare x) ^ 3 +
          (24 * x i * x j * inner ℝ x v) / (normSquare x) ^ 4) := by
  have hQ := (normSquare_pos x hx).ne'
  have hDen2 := ((hasFDerivAt_normSquare x).pow 2).const_mul normalizer
  have hDen3 := ((hasFDerivAt_normSquare x).pow 3).const_mul normalizer
  have hDen2ne : normalizer * (normSquare x) ^ 2 ≠ 0 :=
    mul_ne_zero normalizer_pos.ne' (pow_ne_zero 2 hQ)
  have hDen3ne : normalizer * (normSquare x) ^ 3 ≠ 0 :=
    mul_ne_zero normalizer_pos.ne' (pow_ne_zero 3 hQ)
  have hRecip2 := (hasFDerivAt_inv (𝕜 := ℝ) hDen2ne).comp x hDen2
  have hRecip3 := (hasFDerivAt_inv (𝕜 := ℝ) hDen3ne).comp x hDen3
  have hI := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i
  have hJ := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x j
  have hNumerator := (hI.const_mul (4 : ℝ)).mul hJ
  have h := (hRecip2.const_mul (delta i j)).sub (hNumerator.mul hRecip3)
  change HasFDerivAt (fun y : E4 =>
    delta i j * (normalizer * (normSquare y) ^ 2)⁻¹ -
      (4 * y i * y j) * (normalizer * (normSquare y) ^ 3)⁻¹) _ x at h
  change fderiv ℝ (fun y : E4 =>
    delta i j * (normalizer * (normSquare y) ^ 2)⁻¹ -
      (4 * y i * y j) * (normalizer * (normSquare y) ^ 3)⁻¹) x v = _
  rw [h.fderiv]
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, coordinate_projection_apply,
    innerSL_apply_apply, Pi.mul_apply, smul_eq_mul, Nat.reduceSub, pow_one, two_nsmul]
  field_simp [hQ, Real.pi_ne_zero] <;> ring

run_cmd recordBoundary "ACTUAL_DIRECTIONAL_DERIVATIVE_FORMULA_END"

private theorem kernel_directional_bound (i j : Fin 4) (x v : E4) (hx : x ≠ 0) :
    |fderiv ℝ (kernel i j) x v| ≤ (36 / normalizer) * ‖v‖ / ‖x‖ ^ 5 := by
  have hR : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hQ : 0 < normSquare x := normSquare_pos x hx
  let p := inner ℝ x v
  have hInner : |p| ≤ ‖x‖ * ‖v‖ := by
    simpa only [p, Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ) x v)
  have hTerm1 : |-4 * delta i j * p| ≤ 4 * (‖x‖ * ‖v‖) := by
    rw [abs_mul, abs_mul, show |(-4 : ℝ)| = 4 from by norm_num]
    calc
      _ ≤ (4 * 1) * (‖x‖ * ‖v‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (delta_bound i j) (by norm_num))
          hInner (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hMixed : |v i * x j + x i * v j| ≤ 2 * (‖x‖ * ‖v‖) := by
    calc
      _ ≤ |v i * x j| + |x i * v j| := abs_add_le _ _
      _ ≤ ‖v‖ * ‖x‖ + ‖x‖ * ‖v‖ :=
        add_le_add (coordinate_product_bound v x i j) (coordinate_product_bound x v i j)
      _ = _ := by ring
  have hTerm2 : |4 * (v i * x j + x i * v j)| ≤ 8 * (‖x‖ * ‖v‖) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (4 : ℝ))]
    calc
      _ ≤ 4 * (2 * (‖x‖ * ‖v‖)) := mul_le_mul_of_nonneg_left hMixed (by norm_num)
      _ = _ := by ring
  have hTerm3 : |24 * x i * x j * p| ≤ 24 * (‖x‖ ^ 3 * ‖v‖) := by
    rw [show (24 : ℝ) * x i * x j = 24 * (x i * x j) from mul_assoc _ _ _]
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (24 : ℝ))]
    calc
      _ ≤ (24 * (‖x‖ * ‖x‖)) * (‖x‖ * ‖v‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (coordinate_product_bound x x i j) (by norm_num))
          hInner (abs_nonneg _) (by positivity)
      _ = _ := by ring
  let u₁ := (-4 * delta i j * p) / (normSquare x) ^ 3
  let u₂ := (4 * (v i * x j + x i * v j)) / (normSquare x) ^ 3
  let u₃ := (24 * x i * x j * p) / (normSquare x) ^ 4
  have h1 : |u₁| ≤ (4 * (‖x‖ * ‖v‖)) / (normSquare x) ^ 3 :=
    abs_div_bound hTerm1 (pow_nonneg hQ.le 3)
  have h2 : |u₂| ≤ (8 * (‖x‖ * ‖v‖)) / (normSquare x) ^ 3 :=
    abs_div_bound hTerm2 (pow_nonneg hQ.le 3)
  have h3 : |u₃| ≤ (24 * (‖x‖ ^ 3 * ‖v‖)) / (normSquare x) ^ 4 :=
    abs_div_bound hTerm3 (pow_nonneg hQ.le 4)
  have hNormalizer : 0 ≤ 1 / normalizer := div_nonneg zero_le_one normalizer_pos.le
  rw [kernel_derivative i j x v hx]
  change |(1 / normalizer) * (u₁ - u₂ + u₃)| ≤ _
  rw [abs_mul, abs_of_nonneg hNormalizer]
  calc
    _ ≤ (1 / normalizer) * ((|u₁| + |u₂|) + |u₃|) := by
      apply mul_le_mul_of_nonneg_left _ hNormalizer
      exact (abs_add_le _ _).trans (add_le_add (abs_sub_bound _ _) le_rfl)
    _ ≤ (1 / normalizer) *
        (((4 * (‖x‖ * ‖v‖)) / (normSquare x) ^ 3 +
          (8 * (‖x‖ * ‖v‖)) / (normSquare x) ^ 3) +
          (24 * (‖x‖ ^ 3 * ‖v‖)) / (normSquare x) ^ 4) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) hNormalizer
    _ = _ := by
      dsimp only [normalizer, normSquare]
      field_simp [Real.pi_ne_zero, hR.ne'] <;> ring

run_cmd recordBoundary "ACTUAL_DIRECTIONAL_DERIVATIVE_BOUND_END"

theorem newton_hessian_kernel_size_and_derivative_bounds :
    let K := fun (i j : Fin 4) (x : E4) =>
        (if i = j then 1 else 0) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 2) -
          (4 * x i * x j) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 3);
      ∀ i j : Fin 4,
        ContDiffOn ℝ ∞ (K i j) ({0}ᶜ : Set E4) ∧
        ∀ x : E4, x ≠ 0 →
          |K i j x| ≤ (5 / (2 * Real.pi ^ 2)) / ‖x‖ ^ 4 ∧
          ∀ v : E4, |fderiv ℝ (K i j) x v| ≤
            (36 / (2 * Real.pi ^ 2)) * ‖v‖ / ‖x‖ ^ 5 := by
  intro K i j
  refine ⟨kernel_smooth i j, ?_⟩
  intro x hx
  exact ⟨kernel_size i j x hx, fun v => kernel_directional_bound i j x v hx⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianKernelBounds
