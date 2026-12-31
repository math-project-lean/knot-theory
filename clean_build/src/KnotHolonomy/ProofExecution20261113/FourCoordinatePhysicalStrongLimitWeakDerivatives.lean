import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateCompactWeakL2Subsequence
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakL2PreservesL6Bound
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter
open scoped _root_.Topology ContDiff ENNReal BoundedContinuousFunction

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalStrongLimitWeakDerivatives

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B440:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "ORIGINAL_COMPACT_MEASURE_START"

private def extendByZero (K : Set E4) (f : K →ᵇ ℝ) (x : E4) : ℝ :=
  @dite ℝ (x ∈ K) (Classical.propDecidable (x ∈ K)) (fun hx => f ⟨x, hx⟩) (fun _ => 0)

private theorem extendByZero_measurable {K : Set E4} (hK : MeasurableSet K) (f : K →ᵇ ℝ) :
    Measurable (extendByZero K f) := by
  have hEmbed := MeasurableEmbedding.subtype_coe hK
  have hMeas : Measurable (Function.extend (Subtype.val : K → E4) (fun y : K => f y) (fun _ => 0)) :=
    hEmbed.measurable_extend f.continuous.measurable measurable_const
  have hEq : Function.extend (Subtype.val : K → E4) (fun y : K => f y) (fun _ => 0) =
      extendByZero K f := by
    funext x
    by_cases hx : x ∈ K
    · simpa only [extendByZero, dite_eq_left hx] using
        hEmbed.injective.extend_apply (fun y : K => f y) (fun _ : E4 => (0 : ℝ)) ⟨x, hx⟩
    · have hOutside : ¬ ∃ y : K, (y : E4) = x := by
        rintro ⟨y, rfl⟩
        exact hx y.property
      rw [Function.extend_apply' _ _ _ hOutside]
      simp only [extendByZero, dite_eq_right hx]
  exact hEq ▸ hMeas

private theorem extendByZero_sub_le {K : Set E4} (f g : K →ᵇ ℝ) (x : E4) :
    ‖extendByZero K f x - extendByZero K g x‖ ≤ dist f g := by
  by_cases hx : x ∈ K
  · simpa only [extendByZero, dite_eq_left hx, dist_eq_norm] using
      BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) (⟨x, hx⟩ : K)
  · simpa only [extendByZero, dite_eq_right hx, sub_self, norm_zero] using
      (dist_nonneg : 0 ≤ dist f g)

private theorem integrable_extendByZero_mul {K : Set E4} (hK : MeasurableSet K)
    {μ : Measure E4} {ψ : E4 → ℝ} (hψ : Integrable ψ μ) (f : K →ᵇ ℝ) :
    Integrable (fun x => extendByZero K f x * ψ x) μ := by
  apply hψ.bdd_mul (extendByZero_measurable hK f).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun x => ?_
  have hzero : extendByZero K (BoundedContinuousFunction.const K (0 : ℝ)) x = 0 := by
    by_cases hx : x ∈ K <;> simp [extendByZero, hx]
  simpa only [hzero, sub_zero] using
    extendByZero_sub_le f (BoundedContinuousFunction.const K (0 : ℝ)) x

private theorem integral_extendByZero_mul_tendsto {K : Set E4} (hK : MeasurableSet K)
    {μ : Measure E4} {ψ : E4 → ℝ} (hψ : Integrable ψ μ)
    (v : ℕ → (K →ᵇ ℝ)) (l : K →ᵇ ℝ) (hv : Tendsto v atTop (𝓝 l)) :
    Tendsto (fun n => ∫ x, extendByZero K (v n) x * ψ x ∂μ) atTop
      (𝓝 (∫ x, extendByZero K l x * ψ x ∂μ)) := by
  have hDist : Tendsto (fun n => dist (v n) l) atTop (𝓝 0) := by
    simpa only [dist_self] using hv.dist (tendsto_const_nhds (x := l))
  let C : ℝ := ∫ x, ‖ψ x‖ ∂μ
  have hUpper (n : ℕ) :
      ‖(∫ x, extendByZero K (v n) x * ψ x ∂μ) - ∫ x, extendByZero K l x * ψ x ∂μ‖ ≤
        dist (v n) l * C := by
    have h₁ := integrable_extendByZero_mul hK hψ (v n)
    have h₂ := integrable_extendByZero_mul hK hψ l
    rw [← integral_sub h₁ h₂]
    calc
      _ ≤ ∫ x, ‖extendByZero K (v n) x * ψ x - extendByZero K l x * ψ x‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x, dist (v n) l * ‖ψ x‖ ∂μ := by
        apply integral_mono_ae (h₁.sub h₂).norm (hψ.norm.const_mul _)
        exact Filter.Eventually.of_forall fun x => by
          change ‖extendByZero K (v n) x * ψ x - extendByZero K l x * ψ x‖ ≤ dist (v n) l * ‖ψ x‖
          rw [← sub_mul, norm_mul]
          exact mul_le_mul_of_nonneg_right (extendByZero_sub_le (v n) l x) (norm_nonneg _)
      _ = dist (v n) l * C := integral_const_mul _ _
  apply tendsto_iff_norm_sub_tendsto_zero.2
  exact squeeze_zero (fun _ => norm_nonneg _) hUpper (by simpa only [zero_mul] using hDist.mul_const C)

private theorem continuous_memLp_restrict {K : Set E4} (hK : IsCompact K)
    {μ : Measure E4} [IsFiniteMeasure (μ.restrict K)] {φ : E4 → ℝ}
    (hφ : Continuous φ) (p : ℝ≥0∞) : MemLp φ p (μ.restrict K) := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image hφ.norm.continuousOn
  apply MemLp.of_bound hφ.aestronglyMeasurable C
  exact (ae_restrict_mem hK.isClosed.measurableSet).mono fun x hx => hC ⟨x, hx, rfl⟩

private theorem weak_representative_integral_limit {μ : Measure E4} {J : ℕ → E4 → ℝ}
    {g : Lp ℝ 2 μ} {φ : E4 → ℝ} (hφ : MemLp φ 2 μ)
    (h : ∀ q : Lp ℝ 2 μ, Tendsto (fun n => ∫ x, J n x * q x ∂μ) atTop
      (𝓝 (∫ x, g x * q x ∂μ))) :
    Integrable (fun x => g x * φ x) μ ∧
    Tendsto (fun n => ∫ x, J n x * φ x ∂μ) atTop (𝓝 (∫ x, g x * φ x ∂μ)) := by
  let q := hφ.toLp φ
  have hq : (fun x => q x) =ᵐ[μ] φ := hφ.coeFn_toLp
  have hPair (f : E4 → ℝ) : (fun x => f x * q x) =ᵐ[μ] (fun x => f x * φ x) := by
    filter_upwards [hq] with x hx
    rw [hx]
  refine ⟨?_, ?_⟩
  · have hInt : Integrable (fun x => g x * q x) μ := by
      simpa only [Real.inner_apply] using (L2.integrable_inner (𝕜 := ℝ) g q)
    exact hInt.congr (hPair g)
  · have hT := h q
    rw [integral_congr_ae (hPair g)] at hT
    exact hT.congr' (Filter.Eventually.of_forall fun n => integral_congr_ae (hPair (J n)))

run_cmd recordBoundary "EXACT_TEST_PAIRING_HELPERS_READY"

theorem original_compact_uniform_limit_has_same_weak_derivatives :
let μ : Measure E4 := volume;
  let D := fun (φ : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ φ x (basis i);
  ∀ (K O : Set E4), IsCompact K → IsOpen O → O ⊆ K →
  let μK := μ.restrict K;
  let L := Lp ℝ 2 μK;
  let WD := fun (i : Fin 4) (u g : E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Integrable (fun x : E4 => g x * φ x) μK ∧
      Integrable (fun x : E4 => u x * D φ i x) μK ∧
      (∫ x : E4, g x * φ x ∂μK) = -(∫ x : E4, u x * D φ i x ∂μK);
  ∀ (m : ℕ) (M : ℝ), 0 ≤ M →
  ∀ (u : ℕ → Fin m → E4 → ℝ) (J : ℕ → Fin m → Fin 4 → E4 → ℝ)
    (v : ℕ → Fin m → (K →ᵇ ℝ)) (l : Fin m → (K →ᵇ ℝ)),
    (∀ n j, ∀ᵐ x ∂μK, ∀ hx : x ∈ K, v n j ⟨x, hx⟩ = u n j x) →
    (∀ j, Tendsto (fun n => v n j) atTop (𝓝 (l j))) →
    (∀ n j i, MemLp (J n j i) 6 μK) →
    (∀ n j i, (eLpNorm (J n j i) 6 μK).toReal ≤ M) →
    (∀ n j i, WD i (u n j) (J n j i)) →
    let «u∞» := fun (j : Fin m) (x : E4) => @dite ℝ (x ∈ K) (Classical.propDecidable (x ∈ K)) (fun hx => l j ⟨x, hx⟩) (fun _ => 0);
    ∃ (s : ℕ → ℕ) (g : Fin m → Fin 4 → L),
      StrictMono s ∧
      (∀ j, Tendsto (fun n => v (s n) j) atTop (𝓝 (l j))) ∧
      (∀ j i, MemLp (fun x : E4 => g j i x) 6 μK ∧
        (eLpNorm (fun x : E4 => g j i x) 6 μK).toReal ≤ M) ∧
      (∀ (j : Fin m) (i : Fin 4) (φ : L),
        Tendsto (fun n => ∫ x : E4, J (s n) j i x * φ x ∂μK) atTop
          (𝓝 (∫ x : E4, g j i x * φ x ∂μK))) ∧
      (∀ j i, WD i («u∞» j) (fun x : E4 => g j i x)) := by
  intro μ D K O hK _ _ μK L WD m M hM u J v l huv hUniform hJ hJBound hWD «u∞»
  let _ : IsFiniteMeasure μK := (isFiniteMeasure_restrict (μ := μ) (s := K)).2 (hK.measure_ne_top (μ := μ))
  have hJ2 (n : ℕ) (j : Fin m) (i : Fin 4) : MemLp (J n j i) 2 μK :=
    (hJ n j i).mono_exponent (by norm_num)
  let factor : ℝ≥0∞ := μK Set.univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal)
  have hPower : 0 ≤ (1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) := by norm_num
  have hFactor : factor ≠ (∞ : ℝ≥0∞) :=
    (ENNReal.rpow_lt_top_of_nonneg hPower (measure_ne_top μK Set.univ)).ne
  have hL2Bound (n : ℕ) (j : Fin m) (i : Fin 4) :
      ‖(hJ2 n j i).toLp (J n j i)‖ ≤ M * factor.toReal := by
    rw [Lp.norm_toLp]
    have hCompare : eLpNorm (J n j i) 2 μK ≤ eLpNorm (J n j i) 6 μK * factor :=
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) (hJ n j i).aestronglyMeasurable
    calc
      _ ≤ (eLpNorm (J n j i) 6 μK * factor).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (hJ n j i).eLpNorm_ne_top hFactor) hCompare
      _ = (eLpNorm (J n j i) 6 μK).toReal * factor.toReal := ENNReal.toReal_mul
      _ ≤ M * factor.toReal := mul_le_mul_of_nonneg_right (hJBound n j i) ENNReal.toReal_nonneg
  let flat : (Fin m × Fin 4) ≃ Fin (m * 4) := finProdFinEquiv
  let f (n : ℕ) (k : Fin (m * 4)) : L :=
    (hJ2 n (flat.symm k).1 (flat.symm k).2).toLp (J n (flat.symm k).1 (flat.symm k).2)
  have hfBound (n : ℕ) (k : Fin (m * 4)) : ‖f n k‖ ≤ M * factor.toReal :=
    hL2Bound n (flat.symm k).1 (flat.symm k).2
  have hRep (n : ℕ) (j : Fin m) (i : Fin 4) :
      (fun x => f n (flat (j, i)) x) =ᵐ[μK] J n j i := by
    simpa only [f, Equiv.symm_apply_apply] using (hJ2 n j i).coeFn_toLp
  obtain ⟨s, gFlat, hs, _, hWeak⟩ :=
    FourCoordinateCompactWeakL2Subsequence.original_compact_finite_family_weak_L2_subsequence
      K hK (m * 4) (M * factor.toReal) (mul_nonneg hM ENNReal.toReal_nonneg) f hfBound
  let g (j : Fin m) (i : Fin 4) : L := gFlat (flat (j, i))
  have hSubLimit (j : Fin m) : Tendsto (fun n => v (s n) j) atTop (𝓝 (l j)) :=
    (hUniform j).comp hs.tendsto_atTop
  have hPreserve (j : Fin m) (i : Fin 4) :
      MemLp (fun x : E4 => g j i x) 6 μK ∧
        (eLpNorm (fun x : E4 => g j i x) 6 μK).toReal ≤ M := by
    apply FourCoordinateWeakL2PreservesL6Bound.original_weak_L2_limit_preserves_physical_L6_bound
      K hK (fun n => f (s n) (flat (j, i))) (g j i) M hM
    · intro n
      exact MemLp.ae_eq (hRep (s n) j i).symm (hJ (s n) j i)
    · intro n
      rw [eLpNorm_congr_ae (hRep (s n) j i)]
      exact hJBound (s n) j i
    · exact hWeak (flat (j, i))
  have hTrueWeak (j : Fin m) (i : Fin 4) (φ : L) :
      Tendsto (fun n => ∫ x : E4, J (s n) j i x * φ x ∂μK) atTop
        (𝓝 (∫ x : E4, g j i x * φ x ∂μK)) := by
    apply (hWeak (flat (j, i)) φ).congr'
    refine Filter.Eventually.of_forall fun n => integral_congr_ae ?_
    filter_upwards [hRep (s n) j i] with x hx
    rw [hx]
  refine ⟨s, g, hs, hSubLimit, hPreserve, hTrueWeak, ?_⟩
  intro j i φ hφ hCompact hSupport
  have hKMeas : MeasurableSet K := hK.isClosed.measurableSet
  have hφL : MemLp φ 2 μK := continuous_memLp_restrict hK hφ.continuous 2
  have hLHS := weak_representative_integral_limit (J := fun n => J (s n) j i) (g := g j i)
    hφL (hTrueWeak j i)
  have hDeriv : Continuous (D φ i) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDerivInt : Integrable (D φ i) μK :=
    memLp_one_iff_integrable.mp (continuous_memLp_restrict hK hDeriv 1)
  have hEqRep (n : ℕ) : extendByZero K (v n j) =ᵐ[μK] u n j := by
    filter_upwards [ae_restrict_mem hKMeas, huv n j] with x hx heq
    simpa only [extendByZero, dite_eq_left hx] using heq hx
  have hRHS :
      Tendsto (fun n => ∫ x : E4, u (s n) j x * D φ i x ∂μK) atTop
        (𝓝 (∫ x : E4, «u∞» j x * D φ i x ∂μK)) := by
    refine (integral_extendByZero_mul_tendsto hKMeas hDerivInt
      (fun n => v (s n) j) (l j) (hSubLimit j)).congr' ?_
    refine Filter.Eventually.of_forall fun n => integral_congr_ae ?_
    filter_upwards [hEqRep (s n)] with x hx
    rw [hx]
  refine ⟨hLHS.1, integrable_extendByZero_mul hKMeas hDerivInt (l j), ?_⟩
  have hOther :
      Tendsto (fun n => ∫ x : E4, J (s n) j i x * φ x ∂μK) atTop
        (𝓝 (-(∫ x : E4, «u∞» j x * D φ i x ∂μK))) := by
    exact hRHS.neg.congr' (Filter.Eventually.of_forall fun n =>
      ((hWD (s n) j i) φ hφ hCompact hSupport).2.2.symm)
  exact tendsto_nhds_unique hLHS.2 hOther

run_cmd recordBoundary "EXACT_ORIGINAL_WEAK_DERIVATIVES_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalStrongLimitWeakDerivatives
