import KnotHolonomy.ProofExecution20261113.OriginalTheActualStrongLowerRowsGiveAllSixteenCauchySlotFamilies

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set
open scoped _root_.Topology ContDiff InnerProductSpace BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open Filter MeasureTheory
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (Flat OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
open OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows
open OriginalTheActualStrongLowerRowsGiveAllSixteenCauchySlotFamilies

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSubsequenceReadsTheSameLowerRowsOnEverySmallerBall

theorem one_subsequence_reads_the_same_lower_rows_on_every_smaller_ball :
  ∀ (x₀ : E4), x₀ ∈ Metric.ball (0 : E4) 1 →
    ∀ (P : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ)
      (B : Fin 4 → E4 → Quaternion ℝ) (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
      (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ)),
    (∀ a j i, ContDiff ℝ ∞ (P a j i)) →
    (∀ j, ContDiff ℝ ∞ (B j)) →
    (∀ j, StrongReadAt 3 x₀ (C j)) →
    let d := fun (j : Fin 4) (v : E4 → ℝ) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ))
    let L := fun (j : Fin 4) (n : ℕ) (x : E4) (q : Quaternion ℝ) =>
      B j x * q - q * C j n x
    let h := fun (l s a i : Fin 4) (n : ℕ) (x : E4) =>
      (∑ j, P a j i x * ⟪b s, L j n x (b l)⟫_ℝ) -
      (if a = 0 ∧ s = l then ∑ j, d j (P a j i) x else 0)
    ∀ coord : (Fin 2 × Fin 2) ≃ Fin 4,
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall x₀ R ⊆ Metric.ball (0 : E4) 1 ∧
    ∀ σ : ℕ → ℕ, StrictMono σ →
    ∀ r : ℝ, 0 < r → r < R →
      let O := Metric.ball x₀ r
      ∀ l s a : Fin 4, ∃ jets : ℕ → Slots O,
        (∀ n, OrderedWeakJets O 2 (jets n) ∧
          ∀ᵐ z ∂Flat O, ∀ p : Fin 3 × Fin 4,
            (jets n [] z).ofLp p = h l s a p.2 (σ n) z) ∧
        (∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => jets n u)) ∧
        (∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ z ∂Flat O,
          (∀ n, ‖jets n [] z‖ ≤ K) ∧ CauchySeq (fun n => jets n [] z)) := by
  intro x₀ hx P B C b hP hB hC d L h coord
  obtain ⟨R, hR, hunit, hrows⟩ :=
    the_actual_strong_lower_rows_give_all_sixteen_cauchy_slot_families
      x₀ hx P B C b hP hB hC coord
  refine ⟨R, hR, hunit, ?_⟩
  intro σ hσ r hr hrR O l s a
  obtain ⟨jets, hj, hc, K, hK, hz⟩ := hrows r hr hrR l s a
  refine ⟨fun n => jets (σ n), fun n => hj (σ n), ?_, K, hK, ?_⟩
  · intro u hu
    exact (hc u hu).comp_tendsto hσ.tendsto_atTop
  · filter_upwards [hz] with z hgood
    exact ⟨fun n => hgood.1 (σ n), hgood.2.comp_tendsto hσ.tendsto_atTop⟩

private theorem checkedExpected :
  ∀ (x₀ : E4), x₀ ∈ Metric.ball (0 : E4) 1 →
    ∀ (P : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ)
      (B : Fin 4 → E4 → Quaternion ℝ) (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
      (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ)),
    (∀ a j i, ContDiff ℝ ∞ (P a j i)) →
    (∀ j, ContDiff ℝ ∞ (B j)) →
    (∀ j, StrongReadAt 3 x₀ (C j)) →
    let d := fun (j : Fin 4) (v : E4 → ℝ) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ))
    let L := fun (j : Fin 4) (n : ℕ) (x : E4) (q : Quaternion ℝ) =>
      B j x * q - q * C j n x
    let h := fun (l s a i : Fin 4) (n : ℕ) (x : E4) =>
      (∑ j, P a j i x * ⟪b s, L j n x (b l)⟫_ℝ) -
      (if a = 0 ∧ s = l then ∑ j, d j (P a j i) x else 0)
    ∀ coord : (Fin 2 × Fin 2) ≃ Fin 4,
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall x₀ R ⊆ Metric.ball (0 : E4) 1 ∧
    ∀ σ : ℕ → ℕ, StrictMono σ →
    ∀ r : ℝ, 0 < r → r < R →
      let O := Metric.ball x₀ r
      ∀ l s a : Fin 4, ∃ jets : ℕ → Slots O,
        (∀ n, OrderedWeakJets O 2 (jets n) ∧
          ∀ᵐ z ∂Flat O, ∀ p : Fin 3 × Fin 4,
            (jets n [] z).ofLp p = h l s a p.2 (σ n) z) ∧
        (∀ u : List (Fin 4), u.length ≤ 2 → CauchySeq (fun n => jets n u)) ∧
        (∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ z ∂Flat O,
          (∀ n, ‖jets n [] z‖ ≤ K) ∧ CauchySeq (fun n => jets n [] z)) := one_subsequence_reads_the_same_lower_rows_on_every_smaller_ball

end KnotHolonomy.ProofExecution20261113.OriginalOneSubsequenceReadsTheSameLowerRowsOnEverySmallerBall
