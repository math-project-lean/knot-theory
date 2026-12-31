import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateCompactWeakDerivativeFourier
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateCompactWeakDerivativeFourierMoments

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter
open scoped Topology MeasureTheory ContDiff ENNReal BigOperators InnerProductSpace BoundedContinuousFunction NNReal Pointwise FourierTransform

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B417:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_17ae99e8d530_B417_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B417" then
    IO.FS.withFile "B417_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"




private abbrev Fiber := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev μ₀ : Measure E4 := volume

private def multiplier (i : Fin 4) (ξ : E4) : ℂ :=
  (((2 * Real.pi * ξ i : ℝ) : ℂ) * Complex.I)

private def weakDirection (i : Fin 4) (u g : E4 → Fiber) : Prop :=
  ∀ φ : E4 → Fiber, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Integrable (fun x : E4 => inner ℂ (φ x) (g x)) μ₀ ∧
    Integrable (fun x : E4 => inner ℂ (fderiv ℝ φ x (basis i)) (u x)) μ₀ ∧
    (∫ x : E4, inner ℂ (φ x) (g x) ∂μ₀) =
      -(∫ x : E4, inner ℂ (fderiv ℝ φ x (basis i)) (u x) ∂μ₀)

private theorem repeated_coordinate_transform {K : Set E4} (hK : IsCompact K)
    (i : Fin 4) (u : E4 → Fiber) (hu : Integrable u μ₀) (r : ℕ)
    (V : List (Fin 4) → E4 → Fiber) (hBase : V [] = u)
    (hMem : ∀ w : List (Fin 4), w.length ≤ r →
      MemLp (V w) 2 μ₀ ∧ Function.support (V w) ⊆ K)
    (hWeak : ∀ (w : List (Fin 4)) (j : Fin 4), w.length < r →
      weakDirection j (V w) (V (j :: w)))
    (k : ℕ) (hk : k ≤ r) :
    Integrable (V (List.replicate k i)) μ₀ ∧
      ∀ ξ : E4, (𝓕 (V (List.replicate k i))) ξ = (multiplier i ξ) ^ k • (𝓕 u) ξ := by
  induction k with
  | zero =>
      simp only [List.replicate_zero, hBase, pow_zero, one_smul, forall_const, and_true]
      exact hu
  | succ k ih =>
      have hWord : (List.replicate k i).length < r := by
        simpa only [List.length_replicate] using (show k < r from hk)
      have hNext : (i :: List.replicate k i).length ≤ r := by
        simpa only [List.length_cons, List.length_replicate] using hk
      have hOld := hMem (List.replicate k i) (Nat.le_of_lt hWord)
      have hNew := hMem (i :: List.replicate k i) hNext
      have hStep := FourCoordinateCompactWeakDerivativeFourier.original_compact_weak_direction_fourier
        i K (V (List.replicate k i)) (V (i :: List.replicate k i)) hK
        hOld.2 hNew.2 hOld.1 hNew.1 (hWeak (List.replicate k i) i hWord)
      refine ⟨?_, fun ξ => ?_⟩
      · simpa only [List.replicate_succ] using hStep.2.1
      · have hTrans : (𝓕 (V (i :: List.replicate k i))) ξ =
            multiplier i ξ • (𝓕 (V (List.replicate k i))) ξ := hStep.2.2 ξ
        have hk' : k ≤ r := Nat.le_of_succ_le hk
        rw [List.replicate_succ, hTrans, (ih hk').2 ξ, smul_smul, pow_succ']

run_cmd recordBoundary "ACTUAL_REPEATED_WEAK_FOURIER_SYMBOL_END"

private def mass (f : E4 → Fiber) : ℝ := ∫ x : E4, ‖f x‖ ∂μ₀

private theorem mass_nonneg (f : E4 → Fiber) : 0 ≤ mass f :=
  integral_nonneg (fun _ => norm_nonneg _)

private theorem fourier_norm_le_mass (f : E4 → Fiber) (ξ : E4) :
    ‖(𝓕 f) ξ‖ ≤ mass f := by
  rw [Real.fourier_eq, mass]
  exact (norm_integral_le_integral_norm _).trans (le_of_eq (by simp_rw [Circle.norm_smul]))

private theorem exists_large_coordinate (ξ : E4) :
    ∃ i : Fin 4, ‖ξ‖ ≤ 2 * |ξ i| := by
  by_contra! h
  have hSq (i : Fin 4) : (ξ i)^2 < (‖ξ‖ / 2)^2 := by
    have hlt : |ξ i| < ‖ξ‖ / 2 := by linarith only [h i]
    have hp := mul_pos (sub_pos.mpr hlt)
      (show 0 < ‖ξ‖ / 2 + |ξ i| by linarith only [hlt, abs_nonneg (ξ i)])
    nlinarith only [hp, sq_abs (ξ i)]
  have hNorm : ‖ξ‖ ^ 2 = ∑ i : Fin 4, (ξ i)^2 := EuclideanSpace.real_norm_sq_eq ξ
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hNorm
  change ‖ξ‖ ^ 2 = (ξ 0)^2 + ((ξ 1)^2 + ((ξ 2)^2 + (ξ 3)^2)) at hNorm
  nlinarith only [hNorm, hSq 0, hSq 1, hSq 2, hSq 3]

private theorem scaled_multiplier_norm (i : Fin 4) (ξ : E4) :
    Real.pi⁻¹ * ‖multiplier i ξ‖ = 2 * |ξ i| := by
  have hnonneg : 0 ≤ 2 * Real.pi := mul_nonneg (by norm_num) Real.pi_pos.le
  rw [multiplier, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg hnonneg]
  calc
    _ = (Real.pi⁻¹ * Real.pi) * (2 * |ξ i|) := by ring
    _ = _ := by rw [inv_mul_cancel₀ Real.pi_pos.ne', one_mul]

private theorem decay_moment_bound (n : ℕ) (r y U M : ℝ)
    (hr : 0 ≤ r) (hy : 0 ≤ y) (hU : 0 ≤ U) (hM : 0 ≤ M) (hSmall : y ≤ U)
    (hLarge : 1 ≤ r → r^(n+6) * y ≤ M) :
    r^n * y ≤ (8 * (U + M)) * ((1 + r^2)^3)⁻¹ := by
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).2
  by_cases hs : r ≤ 1
  · have hp : r^n ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hr hs n
    have hr2 : r^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hr hs 2
    have hb : (1+r^2)^3 ≤ 8 := by
      have h := pow_le_pow_left₀ (show 0 ≤ 1 + r^2 by positivity)
        (show 1 + r^2 ≤ (2 : ℝ) by linarith only [hr2]) 3
      norm_num at h
      exact h
    have hy' : r^n * y ≤ U :=
      (mul_le_mul_of_nonneg_right hp hy).trans (by simpa only [one_mul] using hSmall)
    calc
      _ ≤ U * 8 := mul_le_mul hy' hb (by positivity) hU
      _ ≤ 8 * (U + M) := by linarith only [hM]
  · have hr₁ : 1 ≤ r := le_of_lt (lt_of_not_ge hs)
    have hr2 : 1 ≤ r^2 := by
      simpa only [one_pow] using pow_le_pow_left₀ (show 0 ≤ (1 : ℝ) by norm_num) hr₁ 2
    have hb : (1+r^2)^3 ≤ 8 * r^6 := calc
      _ ≤ (2*r^2)^3 := pow_le_pow_left₀ (by positivity) (by linarith only [hr2]) 3
      _ = _ := by ring
    calc
      _ ≤ (r^n * y) * (8 * r^6) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 8 * (r^(n+6) * y) := by rw [pow_add]; ring
      _ ≤ 8 * M := mul_le_mul_of_nonneg_left (hLarge hr₁) (by norm_num)
      _ ≤ 8 * (U + M) := by linarith only [hU]

private theorem integrable_bracket_decay :
    Integrable (fun ξ : E4 => ((1 + ‖ξ‖^2)^3)⁻¹) μ₀ := by
  have hRank : (Module.finrank ℝ E4 : ℝ) < (6 : ℝ) := by
    change (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ℝ) < 6
    norm_num [finrank_euclideanSpace_fin]
  have h := integrable_rpow_neg_one_add_norm_sq (μ := μ₀) hRank
  convert h using 1
  funext ξ
  rw [show -(6 : ℝ) / 2 = -(3 : ℝ) by norm_num, Real.rpow_neg (by positivity)]
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

run_cmd recordBoundary "FOUR_COORDINATE_DECAY_AND_HAAR_BRACKET_END"

private theorem moment_from_repeated_transforms (n : ℕ) (u : E4 → Fiber) (hu : Integrable u μ₀)
    (v : Fin 4 → E4 → Fiber)
    (hFourier : ∀ (i : Fin 4) (ξ : E4), (𝓕 (v i)) ξ =
        multiplier i ξ ^ (n+6) • (𝓕 u) ξ) :
    Integrable (fun ξ : E4 => ‖ξ‖ ^ n * ‖(𝓕 u) ξ‖) μ₀ := by
  let M : ℝ := (Real.pi⁻¹)^(n+6) * ∑ i : Fin 4, mass (v i)
  have hπ : 0 ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
  have hM : 0 ≤ M :=
    mul_nonneg (pow_nonneg hπ _) (Finset.sum_nonneg fun _ _ => mass_nonneg _)
  have hFourierContinuous : Continuous (𝓕 u) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hu
  refine (integrable_bracket_decay.const_mul (8 * (mass u + M))).mono'
    (((continuous_norm.pow n).mul hFourierContinuous.norm).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun ξ => by
    let y : ℝ := ‖(𝓕 u : E4 → Fiber) ξ‖
    have hy : 0 ≤ y := norm_nonneg _
    have hyU : y ≤ mass u := fourier_norm_le_mass u ξ
    change ‖‖ξ‖ ^ n * y‖ ≤ _
    have hNonneg : 0 ≤ ‖ξ‖ ^ n * y := mul_nonneg (pow_nonneg (norm_nonneg ξ) n) hy
    rw [Real.norm_eq_abs, abs_of_nonneg hNonneg]
    refine decay_moment_bound n ‖ξ‖ y (mass u) M
      (norm_nonneg ξ) hy (mass_nonneg u) hM hyU ?_
    intro _
    obtain ⟨i, hi⟩ := exists_large_coordinate ξ
    have hScaled : ‖ξ‖ ≤ Real.pi⁻¹ * ‖multiplier i ξ‖ := by
      rwa [scaled_multiplier_norm]
    have hPower := pow_le_pow_left₀ (norm_nonneg ξ) hScaled (n+6)
    have hTransform : ‖(𝓕 (v i)) ξ‖ = ‖multiplier i ξ‖ ^ (n+6) * y := by
      rw [hFourier i ξ, norm_smul, norm_pow]
    have hFinite : mass (v i) ≤ ∑ j : Fin 4, mass (v j) :=
      Finset.single_le_sum (fun j _ => mass_nonneg (v j)) (Finset.mem_univ i)
    calc
      _ ≤ (Real.pi⁻¹ * ‖multiplier i ξ‖)^(n+6) * y :=
        mul_le_mul_of_nonneg_right hPower hy
      _ = (Real.pi⁻¹)^(n+6) * ‖(𝓕 (v i)) ξ‖ := by rw [mul_pow, hTransform, mul_assoc]
      _ ≤ (Real.pi⁻¹)^(n+6) * mass (v i) :=
        mul_le_mul_of_nonneg_left (fourier_norm_le_mass (v i) ξ) (pow_nonneg hπ _)
      _ ≤ M := mul_le_mul_of_nonneg_left hFinite (pow_nonneg hπ _)

run_cmd recordBoundary "ALL_FINITE_ORDERS_OF_FOURIER_MOMENTS_END"

set_option linter.unusedVariables false in
theorem original_compact_weak_derivative_fourier_all_moments :
    let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
      let μ : Measure E4 := volume;
      let d := fun (u : E4 → C) (i : Fin 4) (x : E4) => fderiv ℝ u x (basis i);
      let WD := fun (i : Fin 4) (u v : E4 → C) =>
        ∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          Integrable (fun x : E4 => inner ℂ (φ x) (v x)) μ ∧
          Integrable (fun x : E4 => inner ℂ (d φ i x) (u x)) μ ∧
          (∫ x : E4, inner ℂ (φ x) (v x) ∂μ) = -(∫ x : E4, inner ℂ (d φ i x) (u x) ∂μ);
      ∀ (K : Set E4) (u : E4 → C),
        IsCompact K → Function.support u ⊆ K → MemLp u 2 μ →
        (∀ r : ℕ, ∃ Vword : List (Fin 4) → E4 → C,
          Vword [] = u ∧
          (∀ w : List (Fin 4), w.length ≤ r →
            MemLp (Vword w) 2 μ ∧ Function.support (Vword w) ⊆ K) ∧
          (∀ (w : List (Fin 4)) (i : Fin 4), w.length < r →
            WD i (Vword w) (Vword (i :: w)))) →
        Integrable u μ ∧
        (∀ n : ℕ, Integrable (fun ξ : E4 => ‖ξ‖ ^ n * ‖(𝓕 u) ξ‖) μ) := by
  intro C μ d WD K u hK hSupp hu₂ hTables
  obtain ⟨V₁, hBase₁, hMem₁, hWeak₁⟩ := hTables 1
  have hMemDer := hMem₁ [0] (by simp)
  have hWD₀ : WD 0 u (V₁ [0]) := by
    simpa only [hBase₁] using hWeak₁ [] 0 (by simp)
  have huI : Integrable u μ :=
    (FourCoordinateCompactWeakDerivativeFourier.original_compact_weak_direction_fourier
      0 K u (V₁ [0]) hK hSupp hMemDer.2 hu₂ hMemDer.1 hWD₀).1
  refine ⟨huI, fun n => ?_⟩
  obtain ⟨V, hBase, hMem, hWeak⟩ := hTables (n+6)
  let v : Fin 4 → E4 → Fiber := fun i => V (List.replicate (n+6) i)
  have hTrans (i : Fin 4) (ξ : E4) :
      (𝓕 (v i)) ξ = multiplier i ξ ^ (n+6) • (𝓕 u) ξ :=
    (repeated_coordinate_transform hK i u huI (n+6) V hBase hMem hWeak (n+6) le_rfl).2 ξ
  exact moment_from_repeated_transforms n u huI v hTrans

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateCompactWeakDerivativeFourierMoments

set_option linter.ambiguousOpen false
set_option linter.unusedVariables false
