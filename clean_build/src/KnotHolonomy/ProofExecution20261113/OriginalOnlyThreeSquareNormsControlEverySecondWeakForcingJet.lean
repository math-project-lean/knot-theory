import KnotHolonomy.ProofExecution20261113.OriginalTheWholeSecondWeakJetOfTheSameRoughCoefficientProduct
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

open OriginalTheWholeSecondWeakJetOfTheSameRoughCoefficientProduct
open OriginalACompactFirstWeakComplexRowHasAnActualFourthMomentBound

namespace KnotHolonomy.ProofExecution20261113.OriginalOnlyThreeSquareNormsControlEverySecondWeakForcingJet

private theorem sum_four (x : ℝ) : (∑ _i : Fin 4, x) = 4 * x := by
  simp [nsmul_eq_mul]

private theorem total_cost {S L u f p : ℝ} {U A P : Fin 4 → ℝ}
    {D Q : Fin 4 → Fin 4 → ℝ}
    (hS : 0 ≤ S) (hL : 0 ≤ L) (hu : 0 ≤ u) (hD : ∀ j k, 0 ≤ D j k)
    (hf : f ≤ S * ∑ j, U j) (hA : ∀ j, A j ≤ S * ∑ k, D j k)
    (hp : p ≤ L * u) (hP : ∀ j, P j ≤ L * (U j + f))
    (hQ : ∀ j k, Q j k ≤ L * (D j k + A j + A k + f)) :
    p + (∑ j, P j) + (∑ j, ∑ k, Q j k) ≤
      (1 + 20 * S) * L * (u + (∑ j, U j) + (∑ j, ∑ k, D j k)) := by
  have HA : (∑ j, A j) ≤ S * ∑ j, ∑ k, D j k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hA i
  have HP : (∑ j, P j) ≤ L * ((∑ j, U j) + 4 * f) := by
    calc
      _ ≤ ∑ j, L * (U j + f) := Finset.sum_le_sum fun j _ => hP j
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_four]
  have HQ : (∑ j, ∑ k, Q j k) ≤
      L * ((∑ j, ∑ k, D j k) + 8 * (∑ j, A j) + 16 * f) := by
    calc
      _ ≤ ∑ j, ∑ k, L * (D j k + A j + A k + f) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hQ j k
      _ = _ := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, sum_four]
        ring
  have d0 : 0 ≤ ∑ j, ∑ k, D j k :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hD j k
  apply (add_le_add (add_le_add hp HP) HQ).trans
  rw [← mul_add, ← mul_add, mul_comm (1 + 20 * S) L, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hL
  linarith only [hf, HA, mul_nonneg hS hu, mul_nonneg hS d0]

theorem three_square_norms_control_every_second_weak_forcing_jet :
∃ C : ℝ, 0 ≤ C ∧
∀ (x₀ : E4) (R : ℝ), 0 < R →
  Metric.closedBall x₀ R ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
  ∀ (K : Set E4) (u : E4 → C4) (U : Fin 4 → E4 → C4) (D : Fin 4 → Fin 4 → E4 → C4)
  (H : E4 → C4 →L[ℂ] C4) (G : Fin 4 → E4 → C4 →L[ℂ] C4)
  (T : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4) (F : ℕ → E4 → C4 →L[ℂ] C4) (L : ℝ),
  IsCompact K → K ⊆ Metric.ball x₀ R → Function.support u ⊆ K → (∀ j, Function.support (U j) ⊆ K) →
  (∀ j k, Function.support (D j k) ⊆ K) →
  MemLp u 2 volume → (∀ j, MemLp (U j) 2 volume) → (∀ j k, MemLp (D j k) 2 volume) →
  (∀ j, firstWeakJet u (U j) j) → (∀ j k, firstWeakJet (U j) (D j k) k) →
  Continuous H → (∀ n, ContDiff ℝ ∞ (F n)) → TendstoUniformlyOn F H atTop K →
  (∀ j, MemLp (G j) 4 volume) → (∀ j k, MemLp (T j k) 4 volume) →
  (∀ j, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (F n) x
    (S4StereographicMetric.basis j) - G j x) 4 (volume.restrict K)) atTop (𝓝 0)) →
  (∀ j k, Tendsto (fun n => eLpNorm (fun x =>
    fderiv ℝ (fun y => fderiv ℝ (F n) y (S4StereographicMetric.basis j)) x
      (S4StereographicMetric.basis k) - T j k x) 4 (volume.restrict K)) atTop (𝓝 0)) →
  0 ≤ L → (∀ x ∈ K, ‖H x‖ ≤ L) →
  (∀ j, (eLpNorm (G j) 4 volume).toReal ≤ L) →
  (∀ j k, (eLpNorm (T j k) 4 volume).toReal ≤ L) →
  let p := fun x => H x (u x)
  let P := fun j x => H x (U j x) + G j x (u x)
  let Q := fun j k x => (H x (D j k x) + G k x (U j x)) + (G j x (U k x) + T j k x (u x))
  Function.support p ⊆ K ∧ (∀ j, Function.support (P j) ⊆ K) ∧
  (∀ j k, Function.support (Q j k) ⊆ K) ∧
  MemLp p 2 volume ∧ (∀ j, MemLp (P j) 2 volume) ∧ (∀ j k, MemLp (Q j k) 2 volume) ∧
  (∀ j, firstWeakJet p (P j) j) ∧ (∀ j k, firstWeakJet (P j) (Q j k) k) ∧
  (eLpNorm p 2 volume).toReal + (∑ j, (eLpNorm (P j) 2 volume).toReal) +
    (∑ j, ∑ k, (eLpNorm (Q j k) 2 volume).toReal) ≤
  C * L * ((eLpNorm u 2 volume).toReal + (∑ j, (eLpNorm (U j) 2 volume).toReal) +
    (∑ j, ∑ k, (eLpNorm (D j k) 2 volume).toReal)) := by
  obtain ⟨S, hS, sob⟩ := the_compact_first_weak_complex_row_has_a_uniform_fourth_moment_bound
  refine ⟨1 + 20 * S, by positivity, ?_⟩
  intro x₀ R hR hbox K u U D H G T F L hK hKB su sU sD hu hU hD d d' hH hF hlim hG hT
    tG tT hL cH cG cT p P Q
  have row := sob x₀ R hR hbox K hK hKB
  obtain ⟨fu, eu⟩ := row u U su hu sU hU d
  have grad (j : Fin 4) := row (U j) (D j) (sU j) (hU j) (sD j) (hD j) (d' j)
  obtain ⟨sp, sP, sQ, mp, mP, mQ, dp, dP, ep, eP, eQ, _⟩ :=
    whole_second_weak_jet_of_the_same_rough_coefficient_product K u U D H G T F L hK
      su sU sD hu hU hD fu (fun j => (grad j).1) d d' hH hF hlim hG hT tG tT hL cH cG cT
  refine ⟨sp, sP, sQ, mp, mP, mQ, dp, dP, ?_⟩
  exact total_cost (u := (eLpNorm u 2 volume).toReal)
    (f := (eLpNorm u 4 volume).toReal)
    (U := fun j => (eLpNorm (U j) 2 volume).toReal)
    (A := fun j => (eLpNorm (U j) 4 volume).toReal)
    (D := fun j k => (eLpNorm (D j k) 2 volume).toReal)
    (p := (eLpNorm p 2 volume).toReal)
    (P := fun j => (eLpNorm (P j) 2 volume).toReal)
    (Q := fun j k => (eLpNorm (Q j k) 2 volume).toReal)
    hS hL ENNReal.toReal_nonneg (fun _ _ => ENNReal.toReal_nonneg)
    eu (fun j => (grad j).2) ep eP eQ

private theorem checkedExpected :
  ∃ C : ℝ, 0 ≤ C ∧
∀ (x₀ : E4) (R : ℝ), 0 < R →
  Metric.closedBall x₀ R ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
  ∀ (K : Set E4) (u : E4 → C4) (U : Fin 4 → E4 → C4) (D : Fin 4 → Fin 4 → E4 → C4)
  (H : E4 → C4 →L[ℂ] C4) (G : Fin 4 → E4 → C4 →L[ℂ] C4)
  (T : Fin 4 → Fin 4 → E4 → C4 →L[ℂ] C4) (F : ℕ → E4 → C4 →L[ℂ] C4) (L : ℝ),
  IsCompact K → K ⊆ Metric.ball x₀ R → Function.support u ⊆ K → (∀ j, Function.support (U j) ⊆ K) →
  (∀ j k, Function.support (D j k) ⊆ K) →
  MemLp u 2 volume → (∀ j, MemLp (U j) 2 volume) → (∀ j k, MemLp (D j k) 2 volume) →
  (∀ j, firstWeakJet u (U j) j) → (∀ j k, firstWeakJet (U j) (D j k) k) →
  Continuous H → (∀ n, ContDiff ℝ ∞ (F n)) → TendstoUniformlyOn F H atTop K →
  (∀ j, MemLp (G j) 4 volume) → (∀ j k, MemLp (T j k) 4 volume) →
  (∀ j, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (F n) x
    (S4StereographicMetric.basis j) - G j x) 4 (volume.restrict K)) atTop (𝓝 0)) →
  (∀ j k, Tendsto (fun n => eLpNorm (fun x =>
    fderiv ℝ (fun y => fderiv ℝ (F n) y (S4StereographicMetric.basis j)) x
      (S4StereographicMetric.basis k) - T j k x) 4 (volume.restrict K)) atTop (𝓝 0)) →
  0 ≤ L → (∀ x ∈ K, ‖H x‖ ≤ L) →
  (∀ j, (eLpNorm (G j) 4 volume).toReal ≤ L) →
  (∀ j k, (eLpNorm (T j k) 4 volume).toReal ≤ L) →
  let p := fun x => H x (u x)
  let P := fun j x => H x (U j x) + G j x (u x)
  let Q := fun j k x => (H x (D j k x) + G k x (U j x)) + (G j x (U k x) + T j k x (u x))
  Function.support p ⊆ K ∧ (∀ j, Function.support (P j) ⊆ K) ∧
  (∀ j k, Function.support (Q j k) ⊆ K) ∧
  MemLp p 2 volume ∧ (∀ j, MemLp (P j) 2 volume) ∧ (∀ j k, MemLp (Q j k) 2 volume) ∧
  (∀ j, firstWeakJet p (P j) j) ∧ (∀ j k, firstWeakJet (P j) (Q j k) k) ∧
  (eLpNorm p 2 volume).toReal + (∑ j, (eLpNorm (P j) 2 volume).toReal) +
    (∑ j, ∑ k, (eLpNorm (Q j k) 2 volume).toReal) ≤
  C * L * ((eLpNorm u 2 volume).toReal + (∑ j, (eLpNorm (U j) 2 volume).toReal) +
    (∑ j, ∑ k, (eLpNorm (D j k) 2 volume).toReal)) := three_square_norms_control_every_second_weak_forcing_jet

end KnotHolonomy.ProofExecution20261113.OriginalOnlyThreeSquareNormsControlEverySecondWeakForcingJet
