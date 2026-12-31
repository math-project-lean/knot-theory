import KnotHolonomy.ProofExecution20261113.OriginalMovedRescalingCombinesItsActualMetricAndForcing
import KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeSuppliesItsActualLocalW16

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalMovedRescalingHasItsActualPhysicalStageMargins

universe u

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball ClosedBall Sphere MetricField)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalNormalizedDeckMetricSuppliesItsActualSmallDilation (pullGram)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)
open OriginalMovedRescalingHasItsActualSmoothMetric (actualAffineScale actualCentredRotation)

open OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeMetricDerivative nativeChristoffel)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)

def ExpectedActualPhysicalDensityKeepsItsOriginalBoundedForcing : Prop :=
  ∀ (O : Set E4) (d f : E4 → ℝ) (M : ℝ), 0 ≤ M →
    MemLp f ⊤ ((volume : Measure E4).restrict O) →
    (∀ᵐ x ∂(volume : Measure E4).restrict O, ‖f x‖ ≤ M) →
    MemLp f ⊤ (physicalVolume O d) ∧
    eLpNorm f ⊤ (physicalVolume O d) ≤ ENNReal.ofReal M

def ExpectedActualMovingRescalingHasItsPhysicalStageMargins : Prop :=
  ∀ (Γ : Type u) (rot : Γ → E4 ≃ₗᵢ[ℝ] E4)
    (U : Set E4) (x₀ : E4) (g : MetricField),
    IsOpen U → x₀ ∈ U → (∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
    (∀ x ∈ U, (g x).PosDef) → g x₀ = 1 →
    (∀ (γ : Γ) x, x ∈ U → actualCentredRotation x₀ (rot γ) x ∈ U →
      g (actualCentredRotation x₀ (rot γ) x) = pullGram (rot γ) (g x)) →
    ∀ (y : ℕ → E4) (s : ℕ → ℝ),
      Tendsto y atTop (nhds x₀) → Tendsto s atTop (nhds 0) → (∀ n, 0 < s n) →
      (∀ n γ, rot γ (y n - x₀) = y n - x₀) →
      ∀ (m : ℕ) (ζ : ℕ → Fin m → Fin 6 → E4 → ℝ) (M : ℝ), 0 ≤ M →
        (∀ n c k, AEStronglyMeasurable (ζ n c k) ((volume : Measure E4).restrict U)) →
        (∀ n c k, ∀ᵐ x ∂(volume : Measure E4).restrict U, ‖ζ n c k x‖ ≤ M) →
        ∃ (W : Set E4) (gm : ℕ → MetricField) (C : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
          (Z : ℕ → Fin m → Fin 6 → E4 → ℝ),
          IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
          (∀ n, Measurable (gm n)) ∧
          (∀ n j i, Measurable fun x => (gm n x)⁻¹ j i) ∧
          (∀ n j i k, Measurable fun x => C n x j i k) ∧
          (∀ n x, actualAffineScale (y n) (s n) x ∈ W →
            gm n x = g (actualAffineScale (y n) (s n) x) ∧
            (∀ j i k, C n x j i k = s n * nativeChristoffel g (actualAffineScale (y n) (s n) x) j i k) ∧
            ∀ c k, Z n c k x = s n ^ 2 * ζ n c k (actualAffineScale (y n) (s n) x)) ∧
          (∀ K : Set E4, IsCompact K →
            (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ K, ‖gm n x - 1‖ ≤ ε) ∧
            (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i,
              ‖(gm n x)⁻¹ j i - (1 : Matrix (Fin 4) (Fin 4) ℝ) j i‖ ≤ ε) ∧
            (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i k, ‖C n x j i k‖ ≤ ε) ∧
            (∀ n c k, MemLp (Z n c k) ⊤ ((volume : Measure E4).restrict K)) ∧
            (∀ n c k, ∀ᵐ x ∂(volume : Measure E4).restrict K, ‖Z n c k x‖ ≤ s n ^ 2 * M) ∧
            (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ c k,
              ∀ᵐ x ∂(volume : Measure E4).restrict K, ‖Z n c k x‖ ≤ ε)) ∧
          ∀ ε > (0 : ℝ), ∀ η₀ > (0 : ℝ), ∀ η₁ > (0 : ℝ), ∀ᶠ n in atTop,
            ∃ (q G : MetricField) (d : E4 → ℝ) (ν : Sphere → Fin 4 → ℝ),
              (∀ i j, ContDiff ℝ ∞ (fun x => q x i j)) ∧ physicalCoefficientRows q d G ν ∧
              (∀ x ∈ ClosedBall, actualAffineScale (y n) (s n) x ∈ W ∧ (q x).PosDef ∧
                q x = gm n x ∧ ‖q x - 1‖ < ε) ∧
              (∀ x ∈ ClosedBall, ∀ j i l,
                nativeMetricDerivative q x j i l = nativeMetricDerivative (gm n) x j i l) ∧
              (∀ x ∈ ClosedBall, ∀ j i k, nativeChristoffel q x j i k = C n x j i k) ∧
              (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |((q x)⁻¹ - 1) i j| ≤ (1 / 128 : ℝ)) ∧
              (∀ x ∈ ClosedBall, ∀ i j : Fin 4, |(G x - 1) i j| ≤ η₀) ∧
              (∀ x ∈ ClosedBall, ∀ i j k : Fin 4,
                |fderiv ℝ (fun z => G z i j) x (S4StereographicMetric.basis k)| ≤ η₁) ∧
              (∀ x ∈ ClosedBall, (1 / 2 : ℝ) ≤ d x ∧ d x ≤ 2) ∧
              (∀ c k,
                MemLp (Z n c k) ⊤ (physicalVolume Ball d) ∧
                eLpNorm (Z n c k) ⊤ (physicalVolume Ball d) ≤ ENNReal.ofReal (s n ^ 2 * M)) ∧
              ∀ (γ : Γ) x, x ∈ ClosedBall →
                d (rot γ x) = d x ∧
                (q (rot γ x))⁻¹ = pullGram (rot γ) ((q x)⁻¹) ∧
                ∀ i j : Fin 4, G (rot γ x) i j = ∑ k : Fin 4, ∑ l : Fin 4,
                  rotationEntry (rot γ) i k * G x k l * rotationEntry (rot γ) j l

set_option Elab.async false

open OriginalCoulombGaugeSuppliesItsActualLocalW16
  (the_actual_nearby_coulomb_metrics_give_their_uniform_density)
open OriginalMovedRescalingCombinesItsActualMetricAndForcing
  (the_same_actual_moving_rescaling_has_its_physical_metric_and_forcing)

theorem the_actual_physical_density_keeps_its_original_bounded_forcing :
    ExpectedActualPhysicalDensityKeepsItsOriginalBoundedForcing := by
  intro O d f M _hM hf hBound
  have hAC : physicalVolume O d ≪ (volume : Measure E4).restrict O :=
    withDensity_absolutelyContinuous _ _
  have hMeas := hf.aestronglyMeasurable.mono_ac hAC
  have hPhysicalBound := hAC.ae_le hBound
  refine ⟨memLp_top_of_bound hMeas M hPhysicalBound, ?_⟩
  rw [eLpNorm_exponent_top hMeas]
  exact eLpNormEssSup_le_of_ae_bound hPhysicalBound

theorem the_same_actual_moving_rescaling_has_its_physical_stage_margins :
    ExpectedActualMovingRescalingHasItsPhysicalStageMargins.{u} := by
  intro Γ rot U x₀ g hOpen hx₀ hg hPosDef hAt hDeck y s hy hs hsPos hRot m ζ M hM hMeas hBound
  obtain ⟨W, gm, C, Z, hWOpen, hxW, hWU, hgm, hInv, hC, hRead, hCompact, hStage⟩ :=
    the_same_actual_moving_rescaling_has_its_physical_metric_and_forcing
      Γ rot U x₀ g hOpen hx₀ hg hPosDef hAt hDeck y s hy hs hsPos hRot m ζ M hM hMeas hBound
  refine ⟨W, gm, C, Z, hWOpen, hxW, hWU, hgm, hInv, hC, hRead, hCompact, ?_⟩
  obtain ⟨η, hη, hDensity⟩ := the_actual_nearby_coulomb_metrics_give_their_uniform_density
  obtain ⟨_, _, _, hMem, hSup, _⟩ := hCompact ClosedBall (isCompact_closedBall (0 : E4) 1)
  have hRestrict : (volume : Measure E4).restrict Ball ≤ (volume : Measure E4).restrict ClosedBall :=
    Measure.restrict_mono Metric.ball_subset_closedBall le_rfl
  intro ε hε η₀ hη₀ η₁ hη₁
  filter_upwards [hStage (min ε η) (lt_min hε hη) η₀ hη₀ η₁ hη₁] with k hk
  obtain ⟨q, G, d, ν, hSmooth, hRows, hSame, hDeriv, hChristoffel, hInverse, hG, hGDeriv, hEquiv⟩ := hk
  have hd := hDensity q G d ν hRows (fun x hx => (hSame x hx).2.2.2.trans_le (min_le_right _ _))
  have hSame' (x : E4) (hx : x ∈ ClosedBall) :
      actualAffineScale (y k) (s k) x ∈ W ∧ (q x).PosDef ∧ q x = gm k x ∧ ‖q x - 1‖ < ε := by
    obtain ⟨hxW, hqPos, hqEq, hqClose⟩ := hSame x hx
    exact ⟨hxW, hqPos, hqEq, hqClose.trans_le (min_le_left ε η)⟩
  have hForcing (c : Fin m) (j : Fin 6) :=
    the_actual_physical_density_keeps_its_original_bounded_forcing Ball d (Z k c j) (s k ^ 2 * M)
      (mul_nonneg (sq_nonneg _) hM) ((hMem k c j).mono_measure hRestrict)
      (ae_mono hRestrict (hSup k c j))
  exact ⟨q, G, d, ν, hSmooth, hRows, hSame', hDeriv, hChristoffel, hInverse, hG, hGDeriv,
    hd, hForcing, hEquiv⟩


end KnotHolonomy.ProofExecution20261113.OriginalMovedRescalingHasItsActualPhysicalStageMargins
