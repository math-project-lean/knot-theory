import KnotHolonomy.ProofExecution20261113.FourCoordinateCompactWeakDerivativeFourier
import KnotHolonomy.ProofExecution20261113.FourCoordinateCompactWeakDerivativeFourierMoments
import KnotHolonomy.ProofExecution20261113.FourCoordinateFourierSmoothRepresentative
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Fourier.FourierTransform

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter
open scoped Topology MeasureTheory ContDiff ENNReal BigOperators InnerProductSpace BoundedContinuousFunction NNReal Pointwise FourierTransform

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000
set_option debug.skipKernelTC false
set_option linter.ambiguousOpen false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateQuantitativeSmoothFourierRepresentative

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B582:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_232187e66cd8_B582_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B582" then
    IO.FS.withFile "B582_RESIDENT_BOUNDARIES.log" .append fun out => do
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
run_cmd recordBoundary "ACTUAL_REPEATED_WEAK_FOURIER_SYMBOL"

private def l1Mass (f : E4 → Fiber) : ℝ := ∫ x : E4, ‖f x‖ ∂μ₀

private theorem l1Mass_nonneg (f : E4 → Fiber) : 0 ≤ l1Mass f :=
  integral_nonneg (fun _ => norm_nonneg _)

private theorem fourier_norm_le_l1Mass (f : E4 → Fiber) (ξ : E4) :
    ‖(𝓕 f) ξ‖ ≤ l1Mass f := by
  rw [Real.fourier_eq, l1Mass]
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

private theorem scalar_decay_bound (r y U D : ℝ) (hr : 0 ≤ r) (hy : 0 ≤ y)
    (hU : 0 ≤ U) (hD : 0 ≤ D) (hSmall : y ≤ U) (hLarge : r^6 * y ≤ D) :
    y ≤ (8 * (U + D)) * ((1 + r^2)^3)⁻¹ := by
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).2
  by_cases hs : r ≤ 1
  · have hr2 : r^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hr hs 2
    have hb : (1+r^2)^3 ≤ 8 := by
      have h := pow_le_pow_left₀ (show 0 ≤ 1 + r^2 by positivity)
        (show 1 + r^2 ≤ (2 : ℝ) by linarith only [hr2]) 3
      norm_num at h
      exact h
    calc
      _ ≤ U * 8 := mul_le_mul hSmall hb (by positivity) hU
      _ ≤ 8 * (U + D) := by linarith only [hD]
  · have hr₁ : 1 ≤ r := le_of_lt (lt_of_not_ge hs)
    have hr2 : 1 ≤ r^2 := by
      simpa only [one_pow] using pow_le_pow_left₀ (show 0 ≤ (1 : ℝ) by norm_num) hr₁ 2
    have hb : (1+r^2)^3 ≤ 8 * r^6 := calc
      _ ≤ (2*r^2)^3 := pow_le_pow_left₀ (by positivity) (by linarith only [hr2]) 3
      _ = _ := by ring
    calc
      _ ≤ y * (8 * r^6) := mul_le_mul_of_nonneg_left hb hy
      _ = 8 * (r^6 * y) := by ring
      _ ≤ 8 * D := mul_le_mul_of_nonneg_left hLarge (by norm_num)
      _ ≤ 8 * (U + D) := by linarith only [hU]

private theorem six_derivative_fourier_bound (u : E4 → Fiber) (v : Fin 4 → E4 → Fiber)
    (hTransform : ∀ (i : Fin 4) (ξ : E4),
      (𝓕 (v i)) ξ = multiplier i ξ ^ 6 • (𝓕 u) ξ) (ξ : E4) :
    ‖(𝓕 u) ξ‖ ≤
      (8 * (l1Mass u + (Real.pi⁻¹)^6 * ∑ i : Fin 4, l1Mass (v i))) * ((1+‖ξ‖^2)^3)⁻¹ := by
  let D : ℝ := (Real.pi⁻¹)^6 * ∑ i : Fin 4, l1Mass (v i)
  let y : ℝ := ‖(𝓕 u) ξ‖
  have hπ : 0 ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
  have hD : 0 ≤ D :=
    mul_nonneg (pow_nonneg hπ _) (Finset.sum_nonneg fun _ _ => l1Mass_nonneg _)
  refine scalar_decay_bound ‖ξ‖ y (l1Mass u) D (norm_nonneg ξ) (norm_nonneg _)
    (l1Mass_nonneg u) hD (fourier_norm_le_l1Mass u ξ) ?_
  obtain ⟨i, hi⟩ := exists_large_coordinate ξ
  have hScaled : ‖ξ‖ ≤ Real.pi⁻¹ * ‖multiplier i ξ‖ := by
    rwa [scaled_multiplier_norm]
  have hPower := pow_le_pow_left₀ (norm_nonneg ξ) hScaled 6
  have hNorm : ‖(𝓕 (v i)) ξ‖ = ‖multiplier i ξ‖ ^ 6 * y := by
    rw [hTransform i ξ, norm_smul, norm_pow]
  have hFinite : l1Mass (v i) ≤ ∑ j : Fin 4, l1Mass (v j) :=
    Finset.single_le_sum (fun j _ => l1Mass_nonneg (v j)) (Finset.mem_univ i)
  calc
    _ ≤ (Real.pi⁻¹ * ‖multiplier i ξ‖)^6 * y :=
      mul_le_mul_of_nonneg_right hPower (norm_nonneg _)
    _ = (Real.pi⁻¹)^6 * ‖(𝓕 (v i)) ξ‖ := by rw [mul_pow, hNorm, mul_assoc]
    _ ≤ (Real.pi⁻¹)^6 * l1Mass (v i) :=
      mul_le_mul_of_nonneg_left (fourier_norm_le_l1Mass (v i) ξ) (pow_nonneg hπ _)
    _ ≤ D := mul_le_mul_of_nonneg_left hFinite (pow_nonneg hπ _)

run_cmd recordBoundary "QUANTITATIVE_SIX_DERIVATIVE_HAAR_DECAY"

private theorem inverse_fourier_norm_le_l1Mass (g : E4 → Fiber) (x : E4) :
    ‖(𝓕⁻ g) x‖ ≤ l1Mass g := by
  rw [Real.fourierInv_eq_fourier_neg]
  exact fourier_norm_le_l1Mass g (-x)

set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem original_compact_word_fourier_inverse_has_uniform_supremum_bound :
let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
  let μ : Measure E4 := volume;
  let d := fun (u : E4 → C) (i : Fin 4) (x : E4) => fderiv ℝ u x (basis i);
  let WD := fun (i : Fin 4) (u v : E4 → C) =>
    ∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x : E4 => inner ℂ (φ x) (v x)) μ ∧
      Integrable (fun x : E4 => inner ℂ (d φ i x) (u x)) μ ∧
      (∫ x : E4, inner ℂ (φ x) (v x) ∂μ) = -(∫ x : E4, inner ℂ (d φ i x) (u x) ∂μ);
  let decay := fun ξ : E4 => ((1 + ‖ξ‖^2)^3)⁻¹;
  let A := 8 * (∫ ξ : E4, decay ξ ∂μ);
  let mass := fun f : E4 → C => ∫ x : E4, ‖f x‖ ∂μ;
  Integrable decay μ ∧ 0 ≤ A ∧
  ∀ (K : Set E4) (u : E4 → C),
    IsCompact K → Function.support u ⊆ K → MemLp u 2 μ →
    (∀ r : ℕ, ∃ Vword : List (Fin 4) → E4 → C,
      Vword [] = u ∧
      (∀ w : List (Fin 4), w.length ≤ r →
        MemLp (Vword w) 2 μ ∧ Function.support (Vword w) ⊆ K) ∧
      (∀ (w : List (Fin 4)) (i : Fin 4), w.length < r →
        WD i (Vword w) (Vword (i :: w)))) →
    let f := 𝓕⁻ (𝓕 u);
    ContDiff ℝ ∞ f ∧ f =ᵐ[μ] u ∧ Function.support f ⊆ K ∧
    ∀ W : List (Fin 4) → E4 → C,
      W [] = u →
      (∀ w : List (Fin 4), w.length ≤ 6 →
        MemLp (W w) 2 μ ∧ Function.support (W w) ⊆ K) →
      (∀ (w : List (Fin 4)) (i : Fin 4), w.length < 6 → WD i (W w) (W (i :: w))) →
      ∀ x : E4, ‖f x‖ ≤ A * (mass u + (Real.pi⁻¹)^6 * ∑ i : Fin 4, mass (W (List.replicate 6 i))) := by

  intro C μ d WD decay A mass
  refine ⟨integrable_bracket_decay, ?_, ?_⟩
  · change 0 ≤ 8 * (∫ ξ : E4, decay ξ ∂μ)
    exact mul_nonneg (by norm_num) (integral_nonneg fun ξ => by
      change 0 ≤ ((1 + ‖ξ‖^2)^3)⁻¹
      positivity)
  intro K u hK hSupp hu₂ hTables f
  obtain ⟨hu, hMom⟩ :=
    FourCoordinateCompactWeakDerivativeFourierMoments.original_compact_weak_derivative_fourier_all_moments
      K u hK hSupp hu₂ hTables
  obtain ⟨hSmooth, hAE, hSupport⟩ :=
    FourCoordinateFourierSmoothRepresentative.original_fourier_inverse_smooth_compact_representative
      K u hK hSupp hu hMom
  run_tac do
    liftM (recordBoundary "SAME_ORIGINAL_SMOOTH_INVERSE_REPRESENTATIVE")
  refine ⟨hSmooth, hAE, hSupport, ?_⟩
  intro W hBase hMem hWeak x
  let v : Fin 4 → E4 → Fiber := fun i => W (List.replicate 6 i)
  have hTransform (i : Fin 4) (ξ : E4) :
      (𝓕 (v i)) ξ = multiplier i ξ ^ 6 • (𝓕 u) ξ :=
    (repeated_coordinate_transform hK i u hu 6 W hBase hMem hWeak 6 le_rfl).2 ξ
  let T := mass u + (Real.pi⁻¹)^6 * ∑ i : Fin 4, mass (v i)
  have hNormIntegrable : Integrable (fun ξ : E4 => ‖(𝓕 u) ξ‖) μ := by
    simpa only [pow_zero, one_mul] using hMom 0
  have hBound (ξ : E4) : ‖(𝓕 u) ξ‖ ≤ (8 * T) * decay ξ :=
    six_derivative_fourier_bound u v hTransform ξ
  have hDecay : Integrable decay μ := integrable_bracket_decay
  have hInv : ‖f x‖ ≤ l1Mass (𝓕 u) := inverse_fourier_norm_le_l1Mass (𝓕 u) x
  have hInt : l1Mass (𝓕 u) ≤ (∫ ξ : E4, (8 * T) * decay ξ ∂μ) :=
    integral_mono hNormIntegrable (hDecay.const_mul (8 * T)) hBound
  have hFactor : (∫ ξ : E4, (8 * T) * decay ξ ∂μ) = A * T := by
    rw [integral_const_mul]
    change (8 * T) * (∫ ξ : E4, decay ξ ∂μ) = (8 * (∫ ξ : E4, decay ξ ∂μ)) * T
    ring
  rw [hFactor] at hInt
  exact hInv.trans hInt

run_cmd recordBoundary "SAME_INVERSE_SUPREMUM_BOUND"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateQuantitativeSmoothFourierRepresentative
