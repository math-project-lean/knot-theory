import KnotHolonomy.ProofExecution20261113.OriginalLocalCurvatureMeasuresHaveACommonWeakSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalPositiveConcentrationSuppliesOneCommonSmallEnergyPlateau

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators BoundedContinuousFunction
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 11000000

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedCurvatureConcentrationProducesTheSameSmallEnergyPlateau

private def recordBoundary (label : String) : Lean.Elab.Command.CommandElabM Unit := do
  let t ← IO.monoMsNow
  Lean.logInfo m!"B946_BOUNDARY {label} {t}"

run_cmd recordBoundary "SOURCE_BEGIN"


run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

theorem the_same_observed_curvature_concentration_has_a_positive_rescaled_plateau :
let E4 := S4StereographicMetric.E4;
  let dχ := fun (χ : E4 → ℝ) (i : Fin 4) (x : E4) =>
    fderiv ℝ χ x (S4StereographicMetric.basis i);
  let μ := fun (e : ℕ → E4 → ℝ) n =>
    (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e n x));
  ∀ K₀ : Set E4, IsCompact K₀ →
    ∀ (e : ℕ → E4 → ℝ) (M : ℝ), 0 ≤ M →
      (∀ n, Integrable (e n) (volume : Measure E4)) →
      (∀ n x, 0 ≤ e n x) →
      (∀ n, ∀ᵐ x ∂(volume.restrict K₀ᶜ : Measure E4), e n x = 0) →
      (∀ n, (∫ x : E4, e n x) ≤ M) →
      ∀ (U : Set E4) (x₀ : E4) (a ε T : ℝ)
        (z₀ : ℕ → E4) (r₀ : ℕ → ℝ),
        IsOpen U → x₀ ∈ U → 0 < a → 0 < ε → 1 < T →
        Tendsto z₀ atTop (𝓝 x₀) → Tendsto r₀ atTop (𝓝 0) →
        (∃ᶠ n in atTop, ENNReal.ofReal a ≤ μ e n (Metric.closedBall (z₀ n) (r₀ n))) →
        ∃ (s : ℕ → ℕ) (ν : Measure E4), StrictMono s ∧ IsFiniteMeasure ν ∧
          ν K₀ᶜ = 0 ∧ ν Set.univ ≤ ENNReal.ofReal M ∧ ENNReal.ofReal a ≤ ν {x₀} ∧
          (∀ φ : E4 →ᵇ ℝ,
            Tendsto (fun n => ∫ x, φ x ∂(μ e (s n))) atTop (𝓝 (∫ x, φ x ∂ν))) ∧
        let K := Metric.closedBall (0 : E4) T;
        let O := Metric.ball (0 : E4) T;
        let P := Metric.closedBall (0 : E4) 1;
        IsCompact K ∧ IsOpen O ∧ O ⊆ K ∧ IsCompact P ∧ P ⊆ O ∧
        ∃ (centres : Finset E4) (α r : ℝ) (N : ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ),
          0 < α ∧ α < (ν {x₀}).toReal ∧ 0 < r ∧
          (centres : Set E4) ⊆ K ∧
          (∀ x ∈ K, ∃ z ∈ centres, x ∈ Metric.ball z 1) ∧
          (centres.card : ℝ) * α < ε ∧
          Tendsto y atTop (𝓝 x₀) ∧ Tendsto ρ atTop (𝓝 0) ∧
          (∀ n, y n ∈ Metric.closedBall x₀ r ∧ 0 < ρ n ∧ ρ n ≤ r ∧
            Metric.closedBall (y n) (ρ n) ⊆ U ∧
            (∫ x in Metric.closedBall (y n) (ρ n), e (s (n+N)) x) = α ∧
            ∀ z ∈ Metric.closedBall x₀ r, ∀ t ≤ ρ n,
              μ e (s (n+N)) (Metric.closedBall z t) ≤ ENNReal.ofReal α) ∧
          let ψ := fun (n : ℕ) (x : E4) => y n + ρ n • x;
          let er := fun n x => ρ n ^ 4 * e (s (n+N)) (ψ n x);
          (∀ n, Integrable (er n) (volume : Measure E4)) ∧
          (∀ n (Q : Set E4), MeasurableSet Q →
            (∫ x in Q, er n x) = (∫ x in ψ n '' Q, e (s (n+N)) x)) ∧
          (∀ n, (∫ x in P, er n x) = α) ∧
          (∀ᶠ n in atTop, ∀ x ∈ K, ψ n x ∈ Metric.closedBall x₀ r) ∧
          (∀ᶠ n in atTop, ∀ z ∈ K, ∀ s : ℝ, s ≤ 1 →
            (∫ x in Metric.closedBall z s, er n x) ≤ α) ∧
          (∀ᶠ n in atTop, (∫ x in K, er n x) ≤ (centres.card : ℝ) * α) ∧
          ∃ (χ θ : E4 → ℝ) (W : Set E4),
            ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
            IsOpen W ∧ P ⊆ W ∧ W ⊆ O ∧
            (∀ x ∈ W, χ x = 1 ∧ ∀ j : Fin 4, dχ χ j x = 0) ∧
            ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ O ∧
            (∀ x ∈ tsupport χ, θ x = 1 ∧ ∀ j : Fin 4, dχ θ j x = 0)
:= by
  intro E4 dχ μ K₀ hK₀ e M hM hIntegrable hNonneg hSupport hBound
    U x₀ a ε T z₀ r₀ hU hx₀ ha hε hT hz₀ hr₀ hFrequent
  obtain ⟨q, hq, hObserved⟩ := extraction_of_frequently_atTop hFrequent
  obtain ⟨k, ν, hk, hFinite, hνSupport, hνBound, hWeak, -, hShrinking⟩ :=
    OriginalLocalCurvatureMeasuresHaveACommonWeakSubsequence.the_original_bounded_curvature_measures_admit_the_same_local_weak_limit
      K₀ hK₀ (e ∘ q) M hM (fun n => hIntegrable (q n)) (fun n => hNonneg (q n))
      (fun n => hSupport (q n)) (fun n => hBound (q n))
  let s : ℕ → ℕ := q ∘ k
  have hs : StrictMono s := hq.comp hk
  have hAtom : ENNReal.ofReal a ≤ ν {x₀} :=
    hShrinking x₀ (z₀ ∘ s) (r₀ ∘ s) a ha (hz₀.comp hs.tendsto_atTop)
      (hr₀.comp hs.tendsto_atTop) (Eventually.of_forall fun n => hObserved (k n))
  have hWeak' (φ : E4 →ᵇ ℝ) :
      Tendsto (fun n => ∫ x, φ x ∂(μ e (s n))) atTop (𝓝 (∫ x, φ x ∂ν)) :=
    hWeak φ
  let := hFinite
  have hPositiveAtom : 0 < (ν {x₀}).toReal :=
    ENNReal.toReal_pos ((ENNReal.ofReal_pos.mpr ha).trans_le hAtom).ne'
      (measure_ne_top ν {x₀})
  refine ⟨s, ν, hs, hFinite, hνSupport, hνBound, hAtom, hWeak', ?_⟩
  exact
    OriginalPositiveConcentrationSuppliesOneCommonSmallEnergyPlateau.the_original_concentration_selects_one_positive_mass_plateau_below_its_local_threshold
      (e ∘ s) (fun n => hIntegrable (s n)) (fun n => hNonneg (s n))
      ν hFinite hWeak' U x₀ ε T hU hx₀ hPositiveAtom hε hT

run_cmd recordBoundary "EXACT_ORIGINAL_PLATEAU_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalObservedCurvatureConcentrationProducesTheSameSmallEnergyPlateau
