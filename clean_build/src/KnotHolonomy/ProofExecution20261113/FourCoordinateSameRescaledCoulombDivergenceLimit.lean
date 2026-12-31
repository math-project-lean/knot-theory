import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateSameRescaledCoulombDivergenceLimit

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter
open scoped _root_.Topology ContDiff ENNReal BigOperators Matrix BoundedContinuousFunction

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B450:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5512c5777889_B450_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B450" then
    IO.FS.withFile "B450_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev dualExp : ℝ≥0∞ := 6 / 5

private theorem six_dual_conjugate : ENNReal.HolderConjugate 6 dualExp := by
  rw [ENNReal.holderConjugate_iff]
  change (6 : ℝ≥0∞)⁻¹ + ((6 : ℝ≥0∞) / 5)⁻¹ = 1
  rw [ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  calc
    (6 : ℝ≥0∞)⁻¹ + 5 / 6 = (6 : ℝ≥0∞)⁻¹ * (1 + 5) := by
      rw [mul_add, mul_one, ENNReal.div_eq_inv_mul]
    _ = 1 := by
      rw [show (1 + 5 : ℝ≥0∞) = 6 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

local instance sixDualConjugacy : ENNReal.HolderConjugate 6 dualExp := six_dual_conjugate

private theorem holder_product_abs_integral {ν : Measure E4} {f φ : E4 → ℝ}
    (hf : MemLp f 6 ν) (hφ : MemLp φ dualExp ν) :
    Integrable (fun x => ‖f x * φ x‖) ν ∧
      (∫ x, ‖f x * φ x‖ ∂ν) ≤ (eLpNorm f 6 ν).toReal * (eLpNorm φ dualExp ν).toReal := by
  let p : E4 → ℝ := fun x => f x * φ x
  have hp : MemLp p 1 ν := (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hf hφ
  refine ⟨(memLp_one_iff_integrable.mp hp).norm, ?_⟩
  have hHolder : eLpNorm p 1 ν ≤ eLpNorm f 6 ν * eLpNorm φ dualExp ν :=
    eLpNorm_smul_le_mul_eLpNorm_of_pos (μ := ν) (φ := f) (f := φ)
      (p := 6) (q := dualExp) (r := 1) (by norm_num)
  change (∫ x, ‖p x‖ ∂ν) ≤ _
  rw [integral_norm_eq_lintegral_enorm hp.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm hp.aestronglyMeasurable]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hφ.eLpNorm_ne_top)
    hHolder).trans_eq ENNReal.toReal_mul

private theorem integral_double_sum_le {ν : Measure E4} {a : Fin 4 → Fin 4 → E4 → ℝ}
    {C : ℝ} (hInt : ∀ j i, Integrable (a j i) ν)
    (hBound : ∀ j i, (∫ x, a j i x ∂ν) ≤ C) :
    (∫ x, ∑ j : Fin 4, ∑ i : Fin 4, a j i x ∂ν) ≤ 16 * C := by
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => hInt j i))]
  calc
    _ = ∑ j : Fin 4, ∑ i : Fin 4, ∫ x, a j i x ∂ν := by
      exact Finset.sum_congr rfl (fun j _ => integral_finsetSum _ (fun i _ => hInt j i))
    _ ≤ ∑ _j : Fin 4, ∑ _i : Fin 4, C :=
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun i _ => hBound j i))
    _ = _ := by
      simp [nsmul_eq_mul]
      ring

run_cmd recordBoundary "TRUE_SIX_DUAL_HOLDER_AND_FINITE_INTEGRAL_SUM_READY"

private abbrev Matrix4 := Matrix (Fin 4) (Fin 4) ℝ

private theorem identity_entry_norm_le_one (j i : Fin 4) :
    ‖(1 : Matrix4) j i‖ ≤ 1 := by
  by_cases h : j = i <;> simp [Matrix.one_apply, h]

private theorem identity_paired_trace (D : Matrix4) :
    (∑ j : Fin 4, ∑ i : Fin 4, (1 : Matrix4) j i * D j i) = ∑ i : Fin 4, D i i := by
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h
    simp [Ne.symm h]
  · simp

private theorem weighted_trace_pointwise_bound (A D : Matrix4)
    (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (u : Fin 4 → ℝ)
    {δ M : ℝ} (hδ : 0 ≤ δ) (hδOne : δ ≤ 1) (_hM : 0 ≤ M)
    (hA : ∀ j i, ‖A j i - (1 : Matrix4) j i‖ ≤ δ)
    (hΓ : ∀ j i k, ‖Γ j i k‖ ≤ δ)
    (hu : ∀ k, ‖u k‖ ≤ M)
    (hCoulomb : -(∑ j : Fin 4, ∑ i : Fin 4, A j i *
      (D j i - ∑ k : Fin 4, Γ j i k * u k)) = 0)
    (φ : ℝ) :
    ‖(∑ i : Fin 4, D i i) * φ‖ ≤
      δ * ((∑ j : Fin 4, ∑ i : Fin 4, ‖D j i * φ‖) + 128 * M * ‖φ‖) := by
  have hA₂ (j i : Fin 4) : ‖A j i‖ ≤ 2 := by
    have hSplit : A j i = (A j i - (1 : Matrix4) j i) + (1 : Matrix4) j i := by ring
    calc
      ‖A j i‖ = ‖(A j i - (1 : Matrix4) j i) + (1 : Matrix4) j i‖ := congrArg norm hSplit
      _ ≤ ‖A j i - (1 : Matrix4) j i‖ + ‖(1 : Matrix4) j i‖ := norm_add_le _ _
      _ ≤ 2 := by linarith only [hA j i, identity_entry_norm_le_one j i, hδOne]
  have hΓ₄ (j i : Fin 4) : ‖∑ k : Fin 4, Γ j i k * u k‖ ≤ 4 * (δ * M) := by
    calc
      _ ≤ ∑ k : Fin 4, ‖Γ j i k * u k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin 4, δ * M := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        rw [norm_mul]
        exact mul_le_mul (hΓ j i k) (hu k) (norm_nonneg _) hδ
      _ = _ := by simp [nsmul_eq_mul]
  let R (j i : Fin 4) := ((1 : Matrix4) j i - A j i) * D j i +
    A j i * ∑ k : Fin 4, Γ j i k * u k
  have hTrace : (∑ i : Fin 4, D i i) = ∑ j : Fin 4, ∑ i : Fin 4, R j i := by
    have hZero := neg_eq_zero.mp hCoulomb
    calc
      _ = (∑ j : Fin 4, ∑ i : Fin 4, (1 : Matrix4) j i * D j i) -
          (∑ j : Fin 4, ∑ i : Fin 4, A j i * (D j i - ∑ k : Fin 4, Γ j i k * u k)) := by
        rw [hZero, sub_zero, identity_paired_trace]
      _ = _ := by
        simp only [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
        dsimp only [R]
        ring
  have hTerm (j i : Fin 4) : ‖R j i * φ‖ ≤ δ * ‖D j i * φ‖ + (8 * (δ * M)) * ‖φ‖ := by
    have hErr₁ : ‖((1 : Matrix4) j i - A j i) * D j i * φ‖ ≤ δ * ‖D j i * φ‖ := by
      rw [mul_assoc, norm_mul, norm_sub_rev ((1 : Matrix4) j i) (A j i)]
      exact mul_le_mul_of_nonneg_right (hA j i) (norm_nonneg _)
    have hErr₂ : ‖(A j i * ∑ k : Fin 4, Γ j i k * u k) * φ‖ ≤ (8 * (δ * M)) * ‖φ‖ := by
      rw [norm_mul, norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc
        _ ≤ 2 * (4 * (δ * M)) := mul_le_mul (hA₂ j i) (hΓ₄ j i) (norm_nonneg _) (by norm_num)
        _ = _ := by ring
    dsimp only [R]
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add hErr₁ hErr₂)
  calc
    _ = ‖∑ j : Fin 4, ∑ i : Fin 4, R j i * φ‖ := by
      rw [hTrace]
      simp only [Finset.sum_mul]
    _ ≤ ∑ j : Fin 4, ‖∑ i : Fin 4, R j i * φ‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin 4, ∑ i : Fin 4, ‖R j i * φ‖ :=
      Finset.sum_le_sum (fun j _ => norm_sum_le _ _)
    _ ≤ ∑ j : Fin 4, ∑ i : Fin 4, (δ * ‖D j i * φ‖ + (8 * (δ * M)) * ‖φ‖) :=
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun i _ => hTerm j i))
    _ = _ := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [nsmul_eq_mul]
      ring

run_cmd recordBoundary "NEGATIVE_ORIGINAL_COULOMB_ROW_POINTWISE_TRACE_ESTIMATE_READY"

private theorem tested_trace_tends_to_zero {ν : Measure E4} {φ : E4 → ℝ}
    (hφq : MemLp φ dualExp ν) (hφ₁ : Integrable φ ν)
    (D : ℕ → Fin 4 → Fin 4 → E4 → ℝ) {M_u M_J : ℝ} (hMu : 0 ≤ M_u) (hMJ : 0 ≤ M_J)
    (hD : ∀ n j i, MemLp (D n j i) 6 ν ∧ (eLpNorm (D n j i) 6 ν).toReal ≤ M_J)
    (hEstimate : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ n in atTop, ∀ᵐ x ∂ν,
      ‖(∑ i : Fin 4, D n i i x) * φ x‖ ≤
        δ * ((∑ j : Fin 4, ∑ i : Fin 4, ‖D n j i x * φ x‖) + 128 * M_u * ‖φ x‖)) :
    Tendsto (fun n => ∫ x, (∑ i : Fin 4, D n i i x) * φ x ∂ν) atTop (𝓝 0) := by
  let C_J := M_J * (eLpNorm φ dualExp ν).toReal
  let C := 16 * C_J + 128 * M_u * (∫ x, ‖φ x‖ ∂ν)
  have hC_J : 0 ≤ C_J := mul_nonneg hMJ ENNReal.toReal_nonneg
  have hC : 0 ≤ C := add_nonneg (mul_nonneg (by norm_num) hC_J)
    (mul_nonneg (mul_nonneg (by norm_num) hMu) (integral_nonneg (fun _ => norm_nonneg _)))
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := min 1 (ε / (1 + C))
  have hεC : 0 < ε / (1 + C) := div_pos hε (by linarith)
  have hδ : 0 < δ := lt_min (by norm_num) hεC
  have hδOne : δ ≤ 1 := min_le_left _ _
  have hδC : δ * C < ε := by
    calc
      _ ≤ (ε / (1 + C)) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC
      _ < (ε / (1 + C)) * (1 + C) := mul_lt_mul_of_pos_left (by linarith) hεC
      _ = ε := div_mul_cancel₀ _ (by linarith)
  filter_upwards [hEstimate δ hδ hδOne] with n hn
  rw [dist_eq_norm, sub_zero]
  let a (j i : Fin 4) (x : E4) := ‖D n j i x * φ x‖
  have haInt (j i : Fin 4) : Integrable (a j i) ν :=
    (holder_product_abs_integral (hD n j i).1 hφq).1
  have haBound (j i : Fin 4) : (∫ x, a j i x ∂ν) ≤ C_J :=
    (holder_product_abs_integral (hD n j i).1 hφq).2.trans
      (mul_le_mul_of_nonneg_right (hD n j i).2 ENNReal.toReal_nonneg)
  have hAInt : Integrable (fun x => ∑ j : Fin 4, ∑ i : Fin 4, a j i x) ν :=
    integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => haInt j i))
  have hLowerInt : Integrable (fun x => (128 * M_u) * ‖φ x‖) ν := hφ₁.norm.const_mul _
  have hMajorant : Integrable (fun x => δ *
      ((∑ j : Fin 4, ∑ i : Fin 4, a j i x) + 128 * M_u * ‖φ x‖)) ν :=
    (hAInt.add hLowerInt).const_mul _
  calc
    _ ≤ ∫ x, δ * ((∑ j : Fin 4, ∑ i : Fin 4, a j i x) + 128 * M_u * ‖φ x‖) ∂ν :=
      norm_integral_le_of_norm_le hMajorant hn
    _ = δ * ((∫ x, ∑ j : Fin 4, ∑ i : Fin 4, a j i x ∂ν) +
        128 * M_u * (∫ x, ‖φ x‖ ∂ν)) := by
      rw [integral_const_mul, integral_add hAInt hLowerInt, integral_const_mul]
    _ ≤ δ * C := mul_le_mul_of_nonneg_left
      (add_le_add (integral_double_sum_le haInt haBound) le_rfl) hδ.le
    _ < ε := hδC

run_cmd recordBoundary "TESTED_INVERSE_GRAM_AND_CONNECTION_ERRORS_VANISH"

private def compactValue (K : Set E4) (w : K →ᵇ ℝ) (x : E4) : ℝ :=
  @dite ℝ (x ∈ K) (Classical.propDecidable (x ∈ K)) (fun hx => w ⟨x, hx⟩) (fun _ => 0)

private theorem tested_raw_field_limit {μ : Measure E4} {K : Set E4} (hK : MeasurableSet K)
    {a : ℕ → E4 → ℝ} (v : ℕ → (K →ᵇ ℝ)) (l : K →ᵇ ℝ)
    (hRep : ∀ n, ∀ᵐ x ∂(μ.restrict K), ∀ hx : x ∈ K, v n ⟨x, hx⟩ = a n x)
    (hLim : Tendsto v atTop (𝓝 l)) {ψ : E4 → ℝ} (hψ : Integrable ψ (μ.restrict K))
    (hInt : ∀ n, Integrable (fun x => a n x * ψ x) (μ.restrict K))
    (hIntLim : Integrable (fun x => compactValue K l x * ψ x) (μ.restrict K)) :
    Tendsto (fun n => ∫ x, a n x * ψ x ∂(μ.restrict K)) atTop
      (𝓝 (∫ x, compactValue K l x * ψ x ∂(μ.restrict K))) := by
  have hDist : Tendsto (fun n => dist (v n) l) atTop (𝓝 0) := by
    simpa only [dist_self] using hLim.dist (tendsto_const_nhds (x := l))
  let C := ∫ x, ‖ψ x‖ ∂(μ.restrict K)
  have hUpper (n : ℕ) :
      ‖(∫ x, a n x * ψ x ∂(μ.restrict K)) -
          (∫ x, compactValue K l x * ψ x ∂(μ.restrict K))‖ ≤ dist (v n) l * C := by
    rw [← integral_sub (hInt n) hIntLim]
    calc
      _ ≤ ∫ x, dist (v n) l * ‖ψ x‖ ∂(μ.restrict K) := by
        apply norm_integral_le_of_norm_le (hψ.norm.const_mul _)
        filter_upwards [ae_restrict_mem (μ := μ) hK, hRep n] with x hx hMatch
        rw [← sub_mul, norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hPoint := BoundedContinuousFunction.dist_coe_le_dist (f := v n) (g := l)
          (⟨x, hx⟩ : K)
        rw [dist_eq_norm, hMatch hx] at hPoint
        simpa only [compactValue, dite_eq_left hx] using hPoint
      _ = _ := integral_const_mul _ _
  apply tendsto_iff_norm_sub_tendsto_zero.2
  exact squeeze_zero (fun _ => norm_nonneg _) hUpper
    (by simpa only [zero_mul] using hDist.mul_const C)

private theorem integral_trace_test_sum {ν : Measure E4} {D : Fin 4 → E4 → ℝ} {φ : E4 → ℝ}
    (hD : ∀ i, Integrable (fun x => D i x * φ x) ν) :
    (∫ x, (∑ i : Fin 4, D i x) * φ x ∂ν) =
      ∑ i : Fin 4, ∫ x, D i x * φ x ∂ν := by
  simp only [Finset.sum_mul]
  exact integral_finsetSum _ (fun i _ => hD i)

run_cmd recordBoundary "ORIGINAL_RAW_FIELDS_AND_LIMIT_WEAK_TEST_TRANSPORT_READY"

theorem original_same_rescaled_limit_retains_euclidean_coulomb_divergence :
let μ : Measure E4 := volume;
  let G4 := Matrix (Fin 4) (Fin 4) ℝ;
  let dφ := fun (φ : E4 → ℝ) (j : Fin 4) (x : E4) => fderiv ℝ φ x (basis j);
  ∀ (K O : Set E4), IsCompact K → IsOpen O → O ⊆ K →
  let μK := μ.restrict K;
  let WD := fun (j : Fin 4) (a aD : E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Integrable (fun x : E4 => aD x * φ x) μK ∧
      Integrable (fun x : E4 => a x * dφ φ j x) μK ∧
      (∫ x : E4, aD x * φ x ∂μK) = -(∫ x : E4, a x * dφ φ j x ∂μK);
  ∀ (m : ℕ) (M_u M_J : ℝ), 0 ≤ M_u → 0 ≤ M_J →
  ∀ (u : ℕ → Fin m → Fin 4 → E4 → ℝ) (J : ℕ → Fin m → Fin 4 → Fin 4 → E4 → ℝ)
    (v : ℕ → Fin m → Fin 4 → (K →ᵇ ℝ)) (l : Fin m → Fin 4 → (K →ᵇ ℝ))
    (g : ℕ → E4 → G4) (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
    (∀ n c i, ∀ᵐ x ∂μK, ∀ hx : x ∈ K, v n c i ⟨x, hx⟩ = u n c i x) →
    (∀ n c i (x : K), ‖v n c i x‖ ≤ M_u) →
    (∀ c i, Tendsto (fun n => v n c i) atTop (𝓝 (l c i))) →
    (∀ n c j i, MemLp (J n c j i) 6 μK ∧ (eLpNorm (J n c j i) 6 μK).toReal ≤ M_J) →
    (∀ n c j i, WD j (u n c i) (J n c j i)) →
    (∀ n j i, AEStronglyMeasurable (fun x : E4 => (g n x)⁻¹ j i) μK) →
    (∀ n j i k, AEStronglyMeasurable (fun x : E4 => Γ n x j i k) μK) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i : Fin 4,
      ‖(g n x)⁻¹ j i - (1 : G4) j i‖ ≤ ε) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i k : Fin 4,
      ‖Γ n x j i k‖ ≤ ε) →
    (∀ n, ∀ᵐ x ∂μK, ∀ c : Fin m,
      -(∑ j : Fin 4, ∑ i : Fin 4, (g n x)⁻¹ j i *
        (J n c j i x - ∑ k : Fin 4, Γ n x j i k * u n c k x)) = 0) →
    let uLim := fun (c : Fin m) (i : Fin 4) (x : E4) =>
      @dite ℝ (x ∈ K) (Classical.propDecidable (x ∈ K)) (fun hx => l c i ⟨x, hx⟩) (fun _ => 0);
    ∀ JLim : Fin m → Fin 4 → Fin 4 → E4 → ℝ,
      (∀ c j i, MemLp (JLim c j i) 6 μK ∧ WD j (uLim c i) (JLim c j i)) →
      ∀ c : Fin m, ∀ᵐ x ∂(μ.restrict O), (∑ i : Fin 4, JLim c i i x) = 0 := by
  intro μ G4 dφ K O hK hO hOK μK WD m M_u M_J hMu hMJ u J v l g Γ
    hRep hvBound hvLim hJ hWD hInvMeas hΓMeas hInv hΓ hCoulomb uLim JLim hJLim c
  let : IsFiniteMeasure μK := ⟨by
    change μ.restrict K Set.univ < (⊤ : ℝ≥0∞)
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hK.measure_lt_top⟩
  have hKMeas := hK.isClosed.measurableSet
  have hKAE := ae_restrict_mem (μ := μ) hKMeas
  have hRawBound (n : ℕ) : ∀ᵐ x ∂μK, ∀ k : Fin 4, ‖u n c k x‖ ≤ M_u := by
    refine Filter.eventually_all.2 (fun k => ?_)
    filter_upwards [hKAE, hRep n c k] with x hx hMatch
    exact hMatch hx ▸ hvBound n c k ⟨x, hx⟩
  have hTest (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ)
      (hφO : tsupport φ ⊆ O) :
      (∫ x, (∑ i : Fin 4, JLim c i i x) * φ x ∂μK) = 0 := by
    have hφq : MemLp φ dualExp μK :=
      (hφ.continuous.memLp_of_hasCompactSupport (p := dualExp) (μ := μ) hφC).mono_measure
        Measure.restrict_le_self
    have hφ₁ : Integrable φ μK := (hφ.continuous.integrable_of_hasCompactSupport hφC).restrict
    have hEstimate (δ : ℝ) (hδ : 0 < δ) (hδOne : δ ≤ 1) :
        ∀ᶠ n in atTop, ∀ᵐ x ∂μK,
          ‖(∑ i : Fin 4, J n c i i x) * φ x‖ ≤
            δ * ((∑ j : Fin 4, ∑ i : Fin 4, ‖J n c j i x * φ x‖) + 128 * M_u * ‖φ x‖) := by
      filter_upwards [hInv δ hδ, hΓ δ hδ] with n hIn hGam
      filter_upwards [hKAE, hRawBound n, hCoulomb n] with x hx hu hCoul
      exact weighted_trace_pointwise_bound ((g n x)⁻¹) (fun j i => J n c j i x)
        (Γ n x) (fun k => u n c k x) hδ.le hδOne hMu (hIn x hx) (hGam x hx) hu
          (hCoul c) (φ x)
    have hTraceZero :=
      tested_trace_tends_to_zero hφq hφ₁ (fun n j i => J n c j i) hMu hMJ
        (fun n j i => hJ n c j i) hEstimate
    have hWD_n (n : ℕ) (i : Fin 4) := hWD n c i i φ hφ hφC hφO
    have hWD_limit (i : Fin 4) := (hJLim c i i).2 φ hφ hφC hφO
    have hDiag (i : Fin 4) :
        Tendsto (fun n => ∫ x, J n c i i x * φ x ∂μK) atTop
          (𝓝 (∫ x, JLim c i i x * φ x ∂μK)) := by
      have hDφ : ContDiff ℝ ∞ (dφ φ i) :=
        (ContinuousLinearMap.apply ℝ ℝ (basis i)).contDiff.comp (hφ.fderiv_right (by simp))
      have hDφC : HasCompactSupport (dφ φ i) := HasCompactSupport.fderiv_apply ℝ hφC (basis i)
      have hDφInt : Integrable (dφ φ i) μK :=
        (hDφ.continuous.integrable_of_hasCompactSupport hDφC).restrict
      have hStrong := tested_raw_field_limit (μ := μ) hKMeas (fun n => v n c i) (l c i)
        (fun n => hRep n c i) (hvLim c i) hDφInt
        (fun n => (hWD_n n i).2.1) (hWD_limit i).2.1
      have hStrongNeg :
          Tendsto (fun n => -(∫ x, u n c i x * dφ φ i x ∂μK)) atTop
            (𝓝 (-(∫ x, uLim c i x * dφ φ i x ∂μK))) := hStrong.neg
      simpa only [(hWD_n _ i).2.2, (hWD_limit i).2.2] using hStrongNeg
    have hEq_n (n : ℕ) :
        (∫ x, (∑ i : Fin 4, J n c i i x) * φ x ∂μK) =
          ∑ i : Fin 4, ∫ x, J n c i i x * φ x ∂μK :=
      integral_trace_test_sum (fun i => (hWD_n n i).1)
    have hEq_limit :
        (∫ x, (∑ i : Fin 4, JLim c i i x) * φ x ∂μK) =
          ∑ i : Fin 4, ∫ x, JLim c i i x * φ x ∂μK :=
      integral_trace_test_sum (fun i => (hWD_limit i).1)
    have hTraceLimit :
        Tendsto (fun n => ∫ x, (∑ i : Fin 4, J n c i i x) * φ x ∂μK) atTop
          (𝓝 (∫ x, (∑ i : Fin 4, JLim c i i x) * φ x ∂μK)) := by
      simpa only [hEq_n, hEq_limit] using tendsto_finsetSum (s := Finset.univ) (fun i _ => hDiag i)
    exact tendsto_nhds_unique hTraceLimit hTraceZero
  have hTraceInt : Integrable (fun x => ∑ i : Fin 4, JLim c i i x) μK :=
    integrable_finsetSum _ (fun i _ => memLp_one_iff_integrable.mp
      ((hJLim c i i).1.mono_exponent (by norm_num)))
  have hTraceAE : ∀ᵐ x ∂μK, x ∈ O → (∑ i : Fin 4, JLim c i i x) = 0 := by
    apply hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hTraceInt.locallyIntegrable.locallyIntegrableOn O)
    intro φ hφ hφC hφO
    simpa only [smul_eq_mul, mul_comm] using hTest φ hφ hφC hφO
  have hRestrict : ∀ᵐ x ∂(μK.restrict O), (∑ i : Fin 4, JLim c i i x) = 0 :=
    (ae_restrict_iff' hO.measurableSet).2 hTraceAE
  simpa only [μK, Measure.restrict_restrict_of_subset hOK] using hRestrict

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateSameRescaledCoulombDivergenceLimit
