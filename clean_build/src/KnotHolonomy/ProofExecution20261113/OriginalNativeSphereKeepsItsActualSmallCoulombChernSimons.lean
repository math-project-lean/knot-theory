import KnotHolonomy.Dots.Development.SphereIntegration.NativeMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

open Set MeasureTheory Matrix
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeSphereKeepsItsActualSmallCoulombChernSimons

def ExpectedWholeB2729 : Prop :=
  let K := Matrix (Fin 2) (Fin 2) ℂ
  let μ : Measure S3 := sphereSurfaceMeasure
  ∀ (A : Fin 3 → S3 → K) (J : Fin 3 → Fin 3 → S3 → K)
    (U V : S3 → ℝ),
    let dA := fun (i j : Fin 3) x => J i j x - J j i x
    let cubic := fun x =>
      A 0 x * A 1 x * A 2 x + A 1 x * A 2 x * A 0 x + A 2 x * A 0 x * A 1 x -
      A 0 x * A 2 x * A 1 x - A 1 x * A 0 x * A 2 x - A 2 x * A 1 x * A 0 x
    let form := fun x =>
      (Matrix.trace (A 0 x * dA 1 2 x + A 1 x * dA 2 0 x + A 2 x * dA 0 1 x +
        (2 / 3 : ℂ) • cubic x)).re / (8 * Real.pi ^ 2)
    let c := ∫ x, form x ∂μ
    (∀ i, Continuous (A i)) → (∀ i j, Continuous (J i j)) →
    (∀ x, 0 ≤ U x ∧ 0 ≤ V x) →
    (∀ x i p q, ‖A i x p q‖ ≤ U x) → (∀ x i j p q, ‖J i j x p q‖ ≤ V x) →
    MemLp U 2 μ → MemLp V 2 μ → Integrable (fun x => U x ^ 3) μ →
    (∀ x, |form x| ≤ (24 * (U x * V x) + 32 * U x ^ 3) / (8 * Real.pi ^ 2)) ∧
    Integrable form μ ∧
    |c| ≤ (24 * (Real.sqrt (∫ x, U x ^ 2 ∂μ) * Real.sqrt (∫ x, V x ^ 2 ∂μ)) +
      32 * (∫ x, U x ^ 3 ∂μ)) / (8 * Real.pi ^ 2) ∧
    ∀ (C e : ℝ), 0 ≤ C → 0 ≤ e → e ≤ 1 →
      (∫ x, U x ^ 2 ∂μ) ≤ (C * e) ^ 2 →
      (∫ x, V x ^ 2 ∂μ) ≤ (C * e) ^ 2 →
      (∫ x, U x ^ 3 ∂μ) ≤ (C * e) ^ 3 →
      |c| ≤ ((24 * C ^ 2 + 32 * C ^ 3) / (8 * Real.pi ^ 2)) * e ^ 2 ∧
      ∀ (read : ℝ) (period : ℤ), read = (period : ℝ) + c →
        |read - (period : ℝ)| ≤ ((24 * C ^ 2 + 32 * C ^ 3) / (8 * Real.pi ^ 2)) * e ^ 2

private abbrev NativeCSMatrix := Matrix (Fin 2) (Fin 2) ℂ

private theorem matrix_mul_entry_norm_le
    (P Q : NativeCSMatrix) {a b : ℝ} (ha : 0 ≤ a)
    (hP : ∀ i j, ‖P i j‖ ≤ a) (hQ : ∀ i j, ‖Q i j‖ ≤ b)
    (i j : Fin 2) : ‖(P * Q) i j‖ ≤ 2 * (a * b) := by
  calc
    ‖(P * Q) i j‖ = ‖∑ k : Fin 2, P i k * Q k j‖ := by rw [Matrix.mul_apply]
    _ ≤ ∑ k : Fin 2, ‖P i k * Q k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin 2, a * b := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      exact mul_le_mul (hP i k) (hQ k j) (norm_nonneg _) ha
    _ = 2 * (a * b) := by rw [Fin.sum_univ_two]; ring

private theorem matrix_trace_norm_le_entries
    (P : NativeCSMatrix) {a : ℝ} (hP : ∀ i j, ‖P i j‖ ≤ a) :
    ‖Matrix.trace P‖ ≤ 2 * a := by
  calc
    ‖Matrix.trace P‖ = ‖P 0 0 + P 1 1‖ := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    _ ≤ ‖P 0 0‖ + ‖P 1 1‖ := norm_add_le _ _
    _ ≤ a + a := add_le_add (hP 0 0) (hP 1 1)
    _ = 2 * a := by ring

private theorem matrix_trace_pair_norm_le
    (P Q : NativeCSMatrix) {a b : ℝ} (ha : 0 ≤ a)
    (hP : ∀ i j, ‖P i j‖ ≤ a) (hQ : ∀ i j, ‖Q i j‖ ≤ b) :
    ‖Matrix.trace (P * Q)‖ ≤ 4 * (a * b) := by
  calc
    ‖Matrix.trace (P * Q)‖ ≤ 2 * (2 * (a * b)) :=
      matrix_trace_norm_le_entries _ (matrix_mul_entry_norm_le P Q ha hP hQ)
    _ = 4 * (a * b) := by ring

private theorem matrix_trace_triple_norm_le
    (P Q R : NativeCSMatrix) {a : ℝ} (ha : 0 ≤ a)
    (hP : ∀ i j, ‖P i j‖ ≤ a) (hQ : ∀ i j, ‖Q i j‖ ≤ a) (hR : ∀ i j, ‖R i j‖ ≤ a) :
    ‖Matrix.trace (P * Q * R)‖ ≤ 8 * a ^ 3 := by
  calc
    ‖Matrix.trace (P * Q * R)‖ ≤ 4 * ((2 * (a * a)) * a) :=
      matrix_trace_pair_norm_le (P * Q) R (by positivity)
        (matrix_mul_entry_norm_le P Q ha hP hQ) hR
    _ = 8 * a ^ 3 := by ring

private theorem norm_three_terms_le (z₀ z₁ z₂ : ℂ) {b : ℝ}
    (h₀ : ‖z₀‖ ≤ b) (h₁ : ‖z₁‖ ≤ b) (h₂ : ‖z₂‖ ≤ b) :
    ‖z₀ + z₁ + z₂‖ ≤ 3 * b := by
  linarith only [norm_add_le z₀ z₁, norm_add_le (z₀ + z₁) z₂, h₀, h₁, h₂]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem the_same_native_sphere_keeps_its_actual_small_coulomb_chern_simons :
    ExpectedWholeB2729 := by
  delta ExpectedWholeB2729
  intro K μ A J U V dA cubic form c hA hJ hNonneg hEntryA hEntryJ hU hV hU3
  let denom := 8 * Real.pi ^ 2
  have hDenom : 0 < denom := by dsimp [denom]; positivity
  have hPoint (x : S3) :
      |form x| ≤ (24 * (U x * V x) + 32 * U x ^ 3) / denom := by
    have hDiff (i j p q) : ‖dA i j x p q‖ ≤ 2 * V x := by
      change ‖J i j x p q - J j i x p q‖ ≤ 2 * V x
      calc
        ‖J i j x p q - J j i x p q‖ ≤ ‖J i j x p q‖ + ‖J j i x p q‖ := norm_sub_le _ _
        _ ≤ V x + V x := add_le_add (hEntryJ x i j p q) (hEntryJ x j i p q)
        _ = 2 * V x := by ring
    have hPair (i j k : Fin 3) : ‖Matrix.trace (A i x * dA j k x)‖ ≤ 8 * (U x * V x) := by
      calc
        ‖Matrix.trace (A i x * dA j k x)‖ ≤ 4 * (U x * (2 * V x)) :=
          matrix_trace_pair_norm_le _ _ (hNonneg x).1 (hEntryA x i) (hDiff j k)
        _ = 8 * (U x * V x) := by ring
    let mixed := A 0 x * dA 1 2 x + A 1 x * dA 2 0 x + A 2 x * dA 0 1 x
    have hMixed : ‖Matrix.trace mixed‖ ≤ 24 * (U x * V x) := by
      simp only [mixed, Matrix.trace_add]
      calc
        _ ≤ 3 * (8 * (U x * V x)) :=
          norm_three_terms_le _ _ _ (hPair 0 1 2) (hPair 1 2 0) (hPair 2 0 1)
        _ = 24 * (U x * V x) := by ring
    let T (i j k : Fin 3) := Matrix.trace (A i x * A j x * A k x)
    have hTriple (i j k : Fin 3) : ‖T i j k‖ ≤ 8 * U x ^ 3 :=
      matrix_trace_triple_norm_le _ _ _ (hNonneg x).1 (hEntryA x i) (hEntryA x j) (hEntryA x k)
    have hCubicTrace : Matrix.trace (cubic x) =
        (T 0 1 2 + T 1 2 0 + T 2 0 1) - (T 0 2 1 + T 1 0 2 + T 2 1 0) := by
      simp only [cubic, T, Matrix.trace_add, Matrix.trace_sub]
      ring
    have hCubic : ‖Matrix.trace (cubic x)‖ ≤ 48 * U x ^ 3 := by
      rw [hCubicTrace]
      calc
        _ ≤ ‖T 0 1 2 + T 1 2 0 + T 2 0 1‖ + ‖T 0 2 1 + T 1 0 2 + T 2 1 0‖ :=
          norm_sub_le _ _
        _ ≤ 3 * (8 * U x ^ 3) + 3 * (8 * U x ^ 3) :=
          add_le_add (norm_three_terms_le _ _ _ (hTriple 0 1 2) (hTriple 1 2 0) (hTriple 2 0 1))
            (norm_three_terms_le _ _ _ (hTriple 0 2 1) (hTriple 1 0 2) (hTriple 2 1 0))
        _ = 48 * U x ^ 3 := by ring
    have hCoeff : ‖(2 / 3 : ℂ)‖ = (2 / 3 : ℝ) := by norm_num [norm_div]
    have hTrace :
        ‖Matrix.trace (mixed + (2 / 3 : ℂ) • cubic x)‖ ≤ 24 * (U x * V x) + 32 * U x ^ 3 := by
      rw [Matrix.trace_add, Matrix.trace_smul]
      calc
        _ ≤ ‖Matrix.trace mixed‖ + ‖(2 / 3 : ℂ) • Matrix.trace (cubic x)‖ := norm_add_le _ _
        _ = ‖Matrix.trace mixed‖ + (2 / 3 : ℝ) * ‖Matrix.trace (cubic x)‖ := by
          rw [norm_smul, hCoeff]
        _ ≤ 24 * (U x * V x) + 32 * U x ^ 3 := by linarith only [hMixed, hCubic]
    change |(Matrix.trace (mixed + (2 / 3 : ℂ) • cubic x)).re / denom| ≤ _
    rw [abs_div, abs_of_pos hDenom]
    exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans hTrace) hDenom.le
  have hDiffCont (i j : Fin 3) : Continuous (dA i j) := (hJ i j).sub (hJ j i)
  have hCubeCont : Continuous cubic := by
    unfold cubic
    fun_prop
  have hFormCont : Continuous form := by
    unfold form
    fun_prop
  have hUV : Integrable (fun x => U x * V x) μ := hU.integrable_mul hV
  have hMajorant : Integrable (fun x => (24 * (U x * V x) + 32 * U x ^ 3) / denom) μ :=
    ((hUV.const_mul 24).add (hU3.const_mul 32)).div_const denom
  have hForm : Integrable form μ :=
    hMajorant.mono' hFormCont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hPoint x)
  have hUExp : MemLp U (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hU
  have hVExp : MemLp V (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hV
  have hHolder :
      (∫ x, U x * V x ∂μ) ≤
        Real.sqrt (∫ x, U x ^ 2 ∂μ) * Real.sqrt (∫ x, V x ^ 2 ∂μ) := by
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using
      integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (Filter.Eventually.of_forall fun x => (hNonneg x).1)
        (Filter.Eventually.of_forall fun x => (hNonneg x).2) hUExp hVExp
  have hC :
      |c| ≤ (24 * (Real.sqrt (∫ x, U x ^ 2 ∂μ) * Real.sqrt (∫ x, V x ^ 2 ∂μ)) +
        32 * (∫ x, U x ^ 3 ∂μ)) / denom := by
    calc
      |c| ≤ ∫ x, |form x| ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) form
      _ ≤ ∫ x, (24 * (U x * V x) + 32 * U x ^ 3) / denom ∂μ :=
        integral_mono hForm.abs hMajorant hPoint
      _ = (24 * (∫ x, U x * V x ∂μ) + 32 * (∫ x, U x ^ 3 ∂μ)) / denom := by
        rw [integral_div, integral_add (hUV.const_mul 24) (hU3.const_mul 32),
          integral_const_mul, integral_const_mul]
      _ ≤ _ := div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left hHolder (by norm_num)) le_rfl) hDenom.le
  refine ⟨hPoint, hForm, hC, ?_⟩
  intro C e hCNonneg heNonneg heOne hUSq hVSq hUCube
  have hProductNonneg : 0 ≤ C * e := mul_nonneg hCNonneg heNonneg
  have hURoot : Real.sqrt (∫ x, U x ^ 2 ∂μ) ≤ C * e :=
    (Real.sqrt_le_sqrt hUSq).trans_eq (Real.sqrt_sq hProductNonneg)
  have hVRoot : Real.sqrt (∫ x, V x ^ 2 ∂μ) ≤ C * e :=
    (Real.sqrt_le_sqrt hVSq).trans_eq (Real.sqrt_sq hProductNonneg)
  have hProduct :
      Real.sqrt (∫ x, U x ^ 2 ∂μ) * Real.sqrt (∫ x, V x ^ 2 ∂μ) ≤ (C * e) ^ 2 := by
    rw [pow_two]
    exact mul_le_mul hURoot hVRoot (Real.sqrt_nonneg _) hProductNonneg
  have hECube : e ^ 3 ≤ e ^ 2 := by
    calc
      e ^ 3 = e ^ 2 * e := by ring
      _ ≤ e ^ 2 * 1 := mul_le_mul_of_nonneg_left heOne (sq_nonneg e)
      _ = e ^ 2 := mul_one _
  have hCube : (∫ x, U x ^ 3 ∂μ) ≤ C ^ 3 * e ^ 2 := by
    refine hUCube.trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hECube (pow_nonneg hCNonneg 3)
  have hFinal : |c| ≤ ((24 * C ^ 2 + 32 * C ^ 3) / denom) * e ^ 2 := by
    calc
      |c| ≤ (24 * (Real.sqrt (∫ x, U x ^ 2 ∂μ) * Real.sqrt (∫ x, V x ^ 2 ∂μ)) +
          32 * (∫ x, U x ^ 3 ∂μ)) / denom := hC
      _ ≤ (24 * (C * e) ^ 2 + 32 * (C ^ 3 * e ^ 2)) / denom :=
        div_le_div_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_left hProduct (by norm_num))
            (mul_le_mul_of_nonneg_left hCube (by norm_num))) hDenom.le
      _ = ((24 * C ^ 2 + 32 * C ^ 3) / denom) * e ^ 2 := by ring
  refine ⟨hFinal, ?_⟩
  intro read period hShift
  have hDiff : read - (period : ℝ) = c := by rw [hShift]; ring
  rw [hDiff]
  exact hFinal

end KnotHolonomy.ProofExecution20261113.OriginalNativeSphereKeepsItsActualSmallCoulombChernSimons
