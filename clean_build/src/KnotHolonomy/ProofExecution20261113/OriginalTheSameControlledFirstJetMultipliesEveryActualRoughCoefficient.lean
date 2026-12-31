import KnotHolonomy.ProofExecution20261113.OriginalStrongCompactCoefficientApproximationDifferentiatesTheWeakRowProduct
import KnotHolonomy.ProofExecution20261113.OriginalACompactFirstWeakComplexRowHasAnActualFourthMomentBound

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 60000000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff BigOperators Pointwise InnerProductSpace ENNReal NNReal
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4 firstWeakJet)

open OriginalStrongCompactCoefficientApproximationDifferentiatesTheWeakRowProduct
open OriginalACompactFirstWeakComplexRowHasAnActualFourthMomentBound

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameControlledFirstJetMultipliesEveryActualRoughCoefficient

private theorem total_cost {A B u v p : ℝ} {J P : Fin 4 → ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hu : 0 ≤ u) (hv : v ≤ B * ∑ i, J i)
    (hp : p ≤ A * u) (hP : ∀ i, P i ≤ A * J i + A * v) :
    p + ∑ i, P i ≤ (A + 4 * A * B) * (u + ∑ i, J i) := by
  calc
    _ ≤ A * u + ∑ i, (A * J i + A * v) :=
      add_le_add hp (Finset.sum_le_sum fun i _ => hP i)
    _ = A * u + (A * (∑ i, J i) + 4 * (A * v)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ A * u + (A * (∑ i, J i) + 4 * (A * (B * ∑ i, J i))) := by
      gcongr
    _ ≤ A * u + (A * (∑ i, J i) + 4 * (A * (B * ∑ i, J i))) + 4 * A * B * u :=
      le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

theorem the_controlled_first_jet_multiplies_every_actual_rough_coefficient :
    ∀ A : ℝ, 0 ≤ A → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (x₀ : E4) (R : ℝ), 0 < R →
      Metric.closedBall x₀ R ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    ∀ K : Set E4, IsCompact K → K ⊆ Metric.ball x₀ R →
    ∀ (u : E4 → C4) (J : Fin 4 → E4 → C4),
      Function.support u ⊆ K → MemLp u 2 volume →
      (∀ i, Function.support (J i) ⊆ K) → (∀ i, MemLp (J i) 2 volume) →
      (∀ i, firstWeakJet u (J i) i) →
    ∀ (H : E4 → C4 →L[ℂ] C4) (G : Fin 4 → E4 → C4 →L[ℂ] C4)
      (F : ℕ → E4 → C4 →L[ℂ] C4),
      Continuous H → (∀ x ∈ K, ‖H x‖ ≤ A) →
      (∀ n, ContDiff ℝ ∞ (F n)) → TendstoUniformlyOn F H atTop K →
      (∀ i, MemLp (G i) 4 volume) → (∀ i, (eLpNorm (G i) 4 volume).toReal ≤ A) →
      (∀ i, Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (F n) x (S4StereographicMetric.basis i) - G i x)
        4 (volume.restrict K)) atTop (𝓝 0)) →
      let p := fun x => H x (u x)
      let P := fun i x => H x (J i x) + G i x (u x)
      Function.support p ⊆ K ∧ MemLp p 2 volume ∧
      (∀ i, Function.support (P i) ⊆ K ∧ MemLp (P i) 2 volume ∧ firstWeakJet p (P i) i) ∧
      (eLpNorm p 2 volume).toReal + (∑ i, (eLpNorm (P i) 2 volume).toReal) ≤
        C * ((eLpNorm u 2 volume).toReal + ∑ i, (eLpNorm (J i) 2 volume).toReal) := by
  intro A hA
  obtain ⟨B, hB, hbound⟩ :=
    the_compact_first_weak_complex_row_has_a_uniform_fourth_moment_bound
  refine ⟨A + 4 * A * B, by positivity, ?_⟩
  intro x₀ R hR hbox K hK hKB u J hs hu hS hJ hw H G F hH hHA hF hlim hG hGA hd p P
  obtain ⟨hu4, hcost⟩ := hbound x₀ R hR hbox K hK hKB u J hs hu hS hJ hw
  have hrow (i : Fin 4) :=
    compact_strong_approximation_differentiates_the_weak_product K u (J i) i H (G i) F A
      hK hs (hS i) hu (hJ i) hu4 (hw i) hH hF hlim (hG i) (hd i) hA hHA
  obtain ⟨hps, _, hp, _, _, hpc, _⟩ := hrow 0
  refine ⟨hps, hp, ?_, ?_⟩
  · intro i
    obtain ⟨_, hPi, _, hmi, hwi, _, _⟩ := hrow i
    exact ⟨hPi, hmi, hwi⟩
  · apply total_cost (J := fun i => (eLpNorm (J i) 2 volume).toReal)
      (P := fun i => (eLpNorm (P i) 2 volume).toReal)
      hA hB ENNReal.toReal_nonneg hcost hpc
    intro i
    obtain ⟨_, _, _, _, _, _, hci⟩ := hrow i
    exact hci.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hGA i) ENNReal.toReal_nonneg))

private theorem checkedExpected :
  ∀ A : ℝ, 0 ≤ A → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (x₀ : E4) (R : ℝ), 0 < R →
      Metric.closedBall x₀ R ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    ∀ K : Set E4, IsCompact K → K ⊆ Metric.ball x₀ R →
    ∀ (u : E4 → C4) (J : Fin 4 → E4 → C4),
      Function.support u ⊆ K → MemLp u 2 volume →
      (∀ i, Function.support (J i) ⊆ K) → (∀ i, MemLp (J i) 2 volume) →
      (∀ i, firstWeakJet u (J i) i) →
    ∀ (H : E4 → C4 →L[ℂ] C4) (G : Fin 4 → E4 → C4 →L[ℂ] C4)
      (F : ℕ → E4 → C4 →L[ℂ] C4),
      Continuous H → (∀ x ∈ K, ‖H x‖ ≤ A) →
      (∀ n, ContDiff ℝ ∞ (F n)) → TendstoUniformlyOn F H atTop K →
      (∀ i, MemLp (G i) 4 volume) → (∀ i, (eLpNorm (G i) 4 volume).toReal ≤ A) →
      (∀ i, Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (F n) x (S4StereographicMetric.basis i) - G i x)
        4 (volume.restrict K)) atTop (𝓝 0)) →
      let p := fun x => H x (u x)
      let P := fun i x => H x (J i x) + G i x (u x)
      Function.support p ⊆ K ∧ MemLp p 2 volume ∧
      (∀ i, Function.support (P i) ⊆ K ∧ MemLp (P i) 2 volume ∧ firstWeakJet p (P i) i) ∧
      (eLpNorm p 2 volume).toReal + (∑ i, (eLpNorm (P i) 2 volume).toReal) ≤
        C * ((eLpNorm u 2 volume).toReal + ∑ i, (eLpNorm (J i) 2 volume).toReal) := the_controlled_first_jet_multiplies_every_actual_rough_coefficient

end KnotHolonomy.ProofExecution20261113.OriginalTheSameControlledFirstJetMultipliesEveryActualRoughCoefficient
