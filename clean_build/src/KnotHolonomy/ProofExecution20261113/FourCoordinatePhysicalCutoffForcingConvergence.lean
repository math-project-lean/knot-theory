import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalCutoffForcingConvergence

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators Matrix

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B462:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "SCALED_L6_COMPARISON_START"

private theorem tendsto_l6_from_scaled_bound
    (ν : Measure E4) (f g : ℕ → E4 → ℝ) (C : ℝ≥0∞)
    (hMeas : ∀ n, AEStronglyMeasurable (f n) ν)
    (hFinite : C ≠ ⊤) (hBound : ∀ n, eLpNorm (g n) 6 ν ≤ C)
    (hSmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᵐ x ∂ν,
      ‖f n x‖ ≤ ε * ‖g n x‖) :
    Tendsto (fun n => eLpNorm (f n) 6 ν) atTop (𝓝 0) := by
  have hCont₀ : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ((ENNReal.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
  have hCont : Tendsto (fun ε : ℝ => ENNReal.ofReal ε * C) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hCont₀ (Or.inr hFinite)
  refine tendsto_order.2 ⟨fun b hb => (not_lt_of_ge (bot_le : (0 : ℝ≥0∞) ≤ b) hb).elim, ?_⟩
  intro b hb
  obtain ⟨ε, hεb, hε⟩ :=
    (((tendsto_order.1 hCont).2 b hb).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  filter_upwards [hSmall ε hε] with n hn
  calc
    eLpNorm (f n) 6 ν ≤ eLpNorm (ε • g n) 6 ν := by
      apply eLpNorm_mono_ae (hMeas n)
      exact hn.mono fun x hx => by
        simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (le_of_lt hε)] using hx
    _ = ENNReal.ofReal ε * eLpNorm (g n) 6 ν := by
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (le_of_lt hε)]
    _ ≤ ENNReal.ofReal ε * C := by gcongr; exact hBound n
    _ < b := hεb

private theorem tendsto_l6_from_uniform_bound
    (ν : Measure E4) [IsFiniteMeasure ν] (f : ℕ → E4 → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hMeas : ∀ n, AEStronglyMeasurable (f n) ν)
    (hSmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᵐ x ∂ν, ‖f n x‖ ≤ ε * C) :
    Tendsto (fun n => eLpNorm (f n) 6 ν) atTop (𝓝 0) := by
  apply tendsto_l6_from_scaled_bound ν f (fun _ _ => C) (eLpNorm (fun _ : E4 => C) 6 ν)
    hMeas (memLp_const C).eLpNorm_lt_top.ne (fun _ => le_rfl)
  simpa only [Real.norm_of_nonneg hC] using hSmall

private theorem tendsto_l6_finite_sum {ι : Type} [Fintype ι] (ν : Measure E4)
    (f : ι → ℕ → E4 → ℝ) (h : ∀ i, Tendsto (fun n => eLpNorm (f i n) 6 ν) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => ∑ i, f i n x) 6 ν) atTop (𝓝 0) := by
  have hSum : Tendsto (fun n => ∑ i, eLpNorm (f i n) 6 ν) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => h i)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum (fun _ => bot_le)
  intro n
  have hs : (fun x => ∑ i, f i n x) = ∑ i, f i n := by
    funext x
    exact (Finset.sum_apply x Finset.univ (fun i => f i n)).symm
  change eLpNorm (fun x => ∑ i, f i n x) 6 ν ≤ ∑ i, eLpNorm (f i n) 6 ν
  rw [hs]
  exact eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 6)

private theorem tendsto_l6_add (ν : Measure E4) (f g : ℕ → E4 → ℝ)
    (hf : Tendsto (fun n => eLpNorm (f n) 6 ν) atTop (𝓝 0))
    (hg : Tendsto (fun n => eLpNorm (g n) 6 ν) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n + g n) 6 ν) atTop (𝓝 0) := by
  have h : Tendsto (fun n => eLpNorm (f n) 6 ν + eLpNorm (g n) 6 ν) atTop (𝓝 0) := by
    simpa only [add_zero] using hf.add hg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun _ => eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 6))

run_cmd recordBoundary "SCALED_L6_COMPARISON_END"
run_cmd recordBoundary "CUBIC_PRODUCT_BOUND_START"

private theorem norm_cutoff_cubic_difference (ε B q q0 u v u0 v0 : ℝ)
    (hq : ‖q - q0‖ ≤ ε) (hu : ‖u - u0‖ ≤ ε) (hv : ‖v - v0‖ ≤ ε)
    (huB : ‖u‖ ≤ B) (hvB : ‖v‖ ≤ B) (hu0B : ‖u0‖ ≤ B) :
    ‖q0 * u0 * v0 - q * u * v‖ ≤ ε * (B * B + ‖q0‖ * B + ‖q0‖ * B) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hq
  have hB : 0 ≤ B := (norm_nonneg _).trans huB
  rw [norm_sub_rev (q0 * u0 * v0) (q * u * v)]
  have hSplit : q * u * v - q0 * u0 * v0 =
      ((q - q0) * u * v + q0 * (u - u0) * v) + q0 * u0 * (v - v0) := by ring
  rw [hSplit]
  have h₁ : ‖(q - q0) * u * v‖ ≤ ε * B * B := by
    simp only [norm_mul]
    gcongr
  have h₂ : ‖q0 * (u - u0) * v‖ ≤ ‖q0‖ * ε * B := by
    simp only [norm_mul]
    gcongr
  have h₃ : ‖q0 * u0 * (v - v0)‖ ≤ ‖q0‖ * B * ε := by
    simp only [norm_mul]
    gcongr
  calc
    _ ≤ (‖(q - q0) * u * v‖ + ‖q0 * (u - u0) * v‖) + ‖q0 * u0 * (v - v0)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (ε * B * B + ‖q0‖ * ε * B) + ‖q0‖ * B * ε :=
      add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by ring

run_cmd recordBoundary "CUBIC_PRODUCT_BOUND_END"
run_cmd recordBoundary "PUBLIC_CUTOFF_FORCING_START"

theorem original_physical_flat_cutoff_forcing_converges_strong_l6 :
let μ : Measure E4 := volume;
  let S := fun (ξ : Fin 4 → ℝ) =>
    (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
       -ξ 1,  ξ 0, -ξ 3,  ξ 2;
       -ξ 2,  ξ 3,  ξ 0, -ξ 1;
       -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Matrix (Fin 4) (Fin 4) ℝ);
  let A := fun k : Fin 4 => S (Pi.single k (1 : ℝ));
  let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
  ∀ (m : ℕ) (K : Set E4), IsCompact K →
  let ν := μ.restrict K;
  ∀ (χ : E4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ K →
  ∀ (u : ℕ → Fin m → Fin 4 → E4 → ℝ) (uL : Fin m → Fin 4 → E4 → ℝ)
    (J : ℕ → Fin m → Fin 4 → Fin 4 → E4 → ℝ)
    (ζ : ℕ → Fin m → Fin 4 → E4 → ℝ)
    (E : ℕ → Fin m → Fin 4 → Fin m → Fin 4 → Fin 4 → E4 → ℝ)
    (Z : ℕ → Fin m → Fin 4 → Fin m → Fin 4 → E4 → ℝ)
    (q : ℕ → Fin m → Fin 4 → Fin m → Fin 4 → Fin m → Fin 4 → E4 → ℝ)
    (q0 : Fin m → Fin 4 → Fin m → Fin 4 → Fin m → Fin 4 → ℝ)
    (M_u M_J : ℝ),
    0 ≤ M_u → 0 ≤ M_J →
    (∀ n c i, AEStronglyMeasurable (u n c i) ν) →
    (∀ c i, AEStronglyMeasurable (uL c i) ν) →
    (∀ n c j i, MemLp (J n c j i) 6 ν ∧ (eLpNorm (J n c j i) 6 ν).toReal ≤ M_J) →
    (∀ n c a, AEStronglyMeasurable (ζ n c a) ν) →
    (∀ n c a d j i, AEStronglyMeasurable (E n c a d j i) ν) →
    (∀ n c a d i, AEStronglyMeasurable (Z n c a d i) ν) →
    (∀ n c a d j e i, AEStronglyMeasurable (q n c a d j e i) ν) →
    (∀ n c i, ∀ᵐ x ∂ν, ‖u n c i x‖ ≤ M_u) →
    (∀ c i, ∀ᵐ x ∂ν, ‖uL c i x‖ ≤ M_u) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᵐ x ∂ν,
      (∀ c i, ‖u n c i x - uL c i x‖ ≤ ε) ∧
      (∀ c a, ‖ζ n c a x‖ ≤ ε) ∧
      (∀ c a d j i, ‖E n c a d j i x‖ ≤ ε) ∧
      (∀ c a d i, ‖Z n c a d i x‖ ≤ ε) ∧
      (∀ c a d j e i, ‖q n c a d j e i x - q0 c a d j e i‖ ≤ ε)) →
    let Q := fun n c a (x : E4) =>
      χ x * (ζ n c a x + (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, E n c a d j i x * J n d j i x) +
        (∑ d : Fin m, ∑ i : Fin 4, Z n c a d i x * u n d i x) -
        (∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
          q n c a d j e i x * u n d j x * u n e i x)) +
      (∑ j : Fin 4, ∑ i : Fin 4, A j a i * D χ j x * u n c i x);
    let QL := fun c a (x : E4) =>
      -(χ x * (∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
        q0 c a d j e i * uL d j x * uL e i x)) +
      (∑ j : Fin 4, ∑ i : Fin 4, A j a i * D χ j x * uL c i x);
    ∀ c a, Tendsto (fun n => eLpNorm (fun x : E4 => Q n c a x - QL c a x) 6 μ) atTop (𝓝 0) := by
  intro μ S A D m K hK ν χ hχ _hχCompact hχK u uL J ζ E Z q q0 M_u M_J
    hMu _hMj huMeas huLMeas hJ hζMeas hEMeas hZMeas hqMeas huB huLB hSmall Q QL c a
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hχm : AEStronglyMeasurable χ ν := hχ.continuous.aestronglyMeasurable
  have hDCont (j : Fin 4) : Continuous (fun x => D χ j x) :=
    (hχ.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
  obtain ⟨Bχ, hBχ⟩ := hK.exists_bound_of_continuousOn hχ.continuous.continuousOn
  have hDb (j : Fin 4) : ∃ B : ℝ, ∀ x ∈ K, ‖D χ j x‖ ≤ B :=
    hK.exists_bound_of_continuousOn (hDCont j).continuousOn
  choose Bder hBder using hDb
  let Cχ := max 0 Bχ
  let Cder := fun j => max 0 (Bder j)
  have hCχ : 0 ≤ Cχ := le_max_left _ _
  have hCder (j : Fin 4) : 0 ≤ Cder j := le_max_left _ _
  have hχB (x : E4) (hx : x ∈ K) : ‖χ x‖ ≤ Cχ :=
    (hBχ x hx).trans (le_max_right _ _)
  have hDerB (j : Fin 4) (x : E4) (hx : x ∈ K) : ‖D χ j x‖ ≤ Cder j :=
    (hBder j x hx).trans (le_max_right _ _)
  have hKae : ∀ᵐ x ∂ν, x ∈ K := ae_restrict_mem hK.measurableSet
  let fζ := fun n x => χ x * ζ n c a x
  let fE := fun n x => ∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4,
    χ x * (E n c a d j i x * J n d j i x)
  let fZ := fun n x => ∑ d : Fin m, ∑ i : Fin 4, χ x * (Z n c a d i x * u n d i x)
  let fq := fun n x => ∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
    χ x * (q0 c a d j e i * uL d j x * uL e i x - q n c a d j e i x * u n d j x * u n e i x)
  let fA := fun n x => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * D χ j x * (u n c i x - uL c i x)
  have hζLimit : Tendsto (fun n => eLpNorm (fζ n) 6 ν) atTop (𝓝 0) := by
    apply tendsto_l6_from_uniform_bound ν fζ Cχ hCχ fun n => hχm.mul (hζMeas n c a)
    intro ε hε
    filter_upwards [hSmall ε hε] with n hn
    filter_upwards [hn, hKae] with x h hx
    change ‖χ x * ζ n c a x‖ ≤ _
    rw [norm_mul, mul_comm ε]
    exact mul_le_mul (hχB x hx) (h.2.1 c a) (norm_nonneg _) hCχ
  have hELimit : Tendsto (fun n => eLpNorm (fE n) 6 ν) atTop (𝓝 0) := by
    dsimp only [fE]
    apply tendsto_l6_finite_sum
    intro d
    apply tendsto_l6_finite_sum
    intro j
    apply tendsto_l6_finite_sum
    intro i
    have hJBound (n : ℕ) : eLpNorm (J n d j i) 6 ν ≤ ENNReal.ofReal M_J := by
      rw [← ENNReal.ofReal_toReal (hJ n d j i).1.eLpNorm_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal (hJ n d j i).2
    apply tendsto_l6_from_scaled_bound ν _ (fun n => Cχ • J n d j i)
      (ENNReal.ofReal Cχ * ENNReal.ofReal M_J)
    · exact fun n => hχm.mul ((hEMeas n c a d j i).mul (hJ n d j i).1.aestronglyMeasurable)
    · exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
    · intro n
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hCχ]
      gcongr
      exact hJBound n
    · intro ε hε
      filter_upwards [hSmall ε hε] with n hn
      filter_upwards [hn, hKae] with x h hx
      simp only [norm_mul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hCχ]
      calc
        _ ≤ Cχ * (ε * ‖J n d j i x‖) := by
          apply mul_le_mul (hχB x hx) _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hCχ
          exact mul_le_mul_of_nonneg_right (h.2.2.1 c a d j i) (norm_nonneg _)
        _ = _ := by ring
  have hZLimit : Tendsto (fun n => eLpNorm (fZ n) 6 ν) atTop (𝓝 0) := by
    dsimp only [fZ]
    apply tendsto_l6_finite_sum
    intro d
    apply tendsto_l6_finite_sum
    intro i
    apply tendsto_l6_from_uniform_bound ν _ (Cχ * M_u) (mul_nonneg hCχ hMu)
      (fun n => hχm.mul ((hZMeas n c a d i).mul (huMeas n d i)))
    intro ε hε
    filter_upwards [hSmall ε hε] with n hn
    filter_upwards [hn, hKae, huB n d i] with x h hx hu
    change ‖χ x * (Z n c a d i x * u n d i x)‖ ≤ ε * (Cχ * M_u)
    rw [norm_mul, norm_mul]
    calc
      _ ≤ Cχ * (ε * M_u) := by
        apply mul_le_mul (hχB x hx) _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hCχ
        exact mul_le_mul (h.2.2.2.1 c a d i) hu (norm_nonneg _) hε.le
      _ = _ := by ring
  have hqLimit : Tendsto (fun n => eLpNorm (fq n) 6 ν) atTop (𝓝 0) := by
    dsimp only [fq]
    apply tendsto_l6_finite_sum
    intro d
    apply tendsto_l6_finite_sum
    intro j
    apply tendsto_l6_finite_sum
    intro e
    apply tendsto_l6_finite_sum
    intro i
    let Cq := M_u * M_u + ‖q0 c a d j e i‖ * M_u + ‖q0 c a d j e i‖ * M_u
    have hCq : 0 ≤ Cq := by dsimp only [Cq]; positivity
    apply tendsto_l6_from_uniform_bound ν _ (Cχ * Cq) (mul_nonneg hCχ hCq)
    · intro n
      exact hχm.mul ((((huLMeas d j).const_mul (q0 c a d j e i)).mul (huLMeas e i)).sub
        (((hqMeas n c a d j e i).mul (huMeas n d j)).mul (huMeas n e i)))
    · intro ε hε
      filter_upwards [hSmall ε hε] with n hn
      filter_upwards [hn, hKae, huB n d j, huB n e i, huLB d j] with x h hx hu hv hu0
      have hCubic := norm_cutoff_cubic_difference ε M_u (q n c a d j e i x) (q0 c a d j e i)
        (u n d j x) (u n e i x) (uL d j x) (uL e i x)
        (h.2.2.2.2 c a d j e i) (h.1 d j) (h.1 e i) hu hv hu0
      have hProduct := mul_le_mul (hχB x hx) hCubic (norm_nonneg _) hCχ
      rw [norm_mul]
      exact hProduct.trans_eq (by change Cχ * (ε * Cq) = ε * (Cχ * Cq); ring)
  have hALimit : Tendsto (fun n => eLpNorm (fA n) 6 ν) atTop (𝓝 0) := by
    dsimp only [fA]
    apply tendsto_l6_finite_sum
    intro j
    apply tendsto_l6_finite_sum
    intro i
    apply tendsto_l6_from_uniform_bound ν _ (‖A j a i‖ * Cder j)
      (mul_nonneg (norm_nonneg _) (hCder j))
      (fun n => ((hDCont j).aestronglyMeasurable.const_mul (A j a i)).mul
        ((huMeas n c i).sub (huLMeas c i)))
    intro ε hε
    filter_upwards [hSmall ε hε] with n hn
    filter_upwards [hn, hKae] with x h hx
    let b : ℝ := A j a i
    change ‖b * D χ j x * (u n c i x - uL c i x)‖ ≤ ε * (‖b‖ * Cder j)
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (‖b‖ * Cder j) * ε := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hDerB j x hx) (norm_nonneg _))
          (h.1 c i) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (hCder j))
      _ = _ := by ring
  have hCombined := tendsto_l6_add ν _ _
    (tendsto_l6_add ν _ _ (tendsto_l6_add ν _ _ (tendsto_l6_add ν _ _ hζLimit hELimit) hZLimit)
      hqLimit) hALimit
  have hSplit (n : ℕ) : (fun x => Q n c a x - QL c a x) =
      fζ n + fE n + fZ n + fq n + fA n := by
    funext x
    dsimp only [Q, QL, fζ, fE, fZ, fq, fA, Pi.add_apply]
    simp only [mul_add, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  have hByRestriction (n : ℕ) :
      eLpNorm (fun x => Q n c a x - QL c a x) 6 μ =
      eLpNorm (fun x => Q n c a x - QL c a x) 6 ν := by
    have hIndicator : K.indicator (fun x => Q n c a x - QL c a x) = (fun x => Q n c a x - QL c a x) := by
      funext x
      by_cases hx : x ∈ K
      · exact Set.indicator_of_mem hx _
      · rw [Set.indicator_of_notMem hx]
        have hs : x ∉ tsupport χ := fun h => hx (hχK h)
        have hχx : χ x = 0 := by
          by_contra h
          exact hs (subset_tsupport χ (show x ∈ Function.support χ from h))
        have hDx (j : Fin 4) : D χ j x = 0 := by
          change fderiv ℝ χ x (basis j) = 0
          rw [fderiv_of_notMem_tsupport ℝ hs, zero_apply]
        dsimp only [Q, QL]
        simp only [hχx, hDx, zero_mul, mul_zero, Finset.sum_const_zero, neg_zero, add_zero, sub_self]
    calc
      _ = eLpNorm (K.indicator (fun x => Q n c a x - QL c a x)) 6 μ :=
        congrArg (fun f : E4 → ℝ => eLpNorm f 6 μ) hIndicator.symm
      _ = _ := eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet
  exact hCombined.congr' (Eventually.of_forall fun n => by
    change eLpNorm (fζ n + fE n + fZ n + fq n + fA n) 6 ν =
      eLpNorm (fun x => Q n c a x - QL c a x) 6 μ
    rw [hByRestriction n, hSplit n])

run_cmd recordBoundary "PUBLIC_CUTOFF_FORCING_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalCutoffForcingConvergence
