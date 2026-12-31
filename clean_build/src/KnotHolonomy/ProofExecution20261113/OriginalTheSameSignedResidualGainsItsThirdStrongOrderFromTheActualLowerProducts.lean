import KnotHolonomy.ProofExecution20261113.OriginalAllSixteenActualLowerProductsGiveOneCauchySignedForcing
import KnotHolonomy.ProofExecution20261113.OriginalSignedPhysicalHodgeRowsWithZerothReadAndForcingConvergeInEveryHigherInteriorSlot

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 96000000
set_option maxRecDepth 50000
set_option synthInstance.maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators
open scoped Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (G4 signedPrincipal)
open OriginalAllSixteenActualLowerProductsGiveOneCauchySignedForcing
open OriginalSignedPhysicalHodgeRowsWithZerothReadAndForcingConvergeInEveryHigherInteriorSlot

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameSignedResidualGainsItsThirdStrongOrderFromTheActualLowerProducts

theorem the_same_signed_residual_gains_its_third_strong_order_from_the_actual_lower_products :
  ∃ δ : ℝ, 0 < δ ∧ δ < 1/16 ∧
  ∀ (x₀ : V) (R : ℝ), 0 < R →
    Metric.closedBall x₀ R ⊆ {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
    Metric.closedBall x₀ R ⊆ Metric.ball (0 : V) 1 →
    let O := Metric.ball x₀ R
    let muO := (volume : Measure V).restrict O
    ∀ (r : ℝ), 0 < r → r < R →
    let D := Metric.ball x₀ r
    let muD := (volume : Measure V).restrict D
    ∀ (H : Fin 4 → Fin 4 → ℕ → Slots O) (X : Fin 4 → ℕ → Slots O),
    let good := fun a : ℕ → Slots O =>
      (∀ n, OrderedWeakJets O 2 (a n)) ∧
      (∀ l : List (Fin 4), l.length ≤ 2 → CauchySeq (fun n => a n l)) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ᵐ x ∂muO,
        (∀ n, ‖a n [] x‖ ≤ L) ∧ CauchySeq (fun n => a n [] x)
    (∀ s a, good (H s a)) → (∀ s, good (X s)) →
    ∀ U : Set V, IsOpen U → closure O ⊆ U →
    ∀ weight : Fin 4 → V → ℝ, (∀ a, ContDiffOn ℝ ∞ (weight a) U) →
    let F := fun (n : ℕ) (x : V) =>
      (WithLp.toLp 2 (fun p : Fin 3 × Fin 4 =>
        weight p.2 x * ∑ s : Fin 4, ∑ i : Fin 4,
          (H s p.2 n [] x).ofLp (0, i) * (X s n [] x).ofLp (0, i)) : C)
    U ⊆ {z : V | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
    ∀ (G : V → G4) (ε : ℝ), (ε = 1 ∨ ε = -1) → ContDiffOn ℝ ∞ G U →
    (∀ x ∈ U, (G x).PosDef ∧ ∀ i j : Fin 4, |(1 : G4) i j - (G x)⁻¹ i j| ≤ δ) →
    ∀ P : Set V, IsOpen P → closure P ⊆ D →
    ∀ u : ℕ → Slots D, (∀ n, OrderedWeakJets D 1 (u n)) →
    (∀ n, (fun x => ∑ j : Fin 4, signedPrincipal (G x) ε j (u n [j] x)) =ᵐ[muD] F n) →
    CauchySeq (fun n => u n []) →
    ∃ v : ℕ → Slots P, (∀ n, OrderedWeakJets P 3 (v n)) ∧
      (∀ n, ∀ w : List (Fin 4), w.length ≤ 1 →
        (fun x => v n w x) =ᵐ[(volume : Measure V).restrict P] fun x => u n w x) ∧
      ∃ q : Slots P, ∀ w : List (Fin 4), w.length ≤ 3 →
        CauchySeq (fun n => v n w) ∧ Tendsto (fun n => v n w) atTop (𝓝 (q w)) := by
  obtain ⟨δ, hδ, hsmall, hgain⟩ :=
    the_actual_signed_metric_row_gives_strong_local_convergence_from_the_original_zeroth_and_forcing_words
  refine ⟨δ, hδ, hsmall, ?_⟩
  intro x₀ R hR hchart hunit O muO r hr hrR D muD H X good hH hX U hU hOU weight hw F
    hbox G ε hε hG hgram P hP hPD u hu hrow hzero
  obtain ⟨f, hf, hseq⟩ :=
    all_sixteen_actual_lower_products_give_one_cauchy_signed_forcing
      x₀ R hR hchart hunit r hr hrR H X hH hX U hU hOU weight hw
  have hcD : IsCompact (closure D) :=
    (isCompact_closedBall x₀ r).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hDO : closure D ⊆ O :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hrR)
  have hDU : closure D ⊆ U := hDO.trans (subset_closure.trans hOU)
  have hforcing (n : ℕ) : OrderedWeakJets D 2 (f n) := (hf n).1
  have heq (n : ℕ) :
      (fun x => ∑ j : Fin 4, signedPrincipal (G x) ε j (u n [j] x)) =ᵐ[muD]
        fun x => f n [] x :=
    (hrow n).trans (hf n).2.symm
  exact hgain U D P G ε hU hbox hε hG hgram Metric.isOpen_ball hcD hDU
    hP hPD 2 u f hu hforcing heq hzero hseq

private theorem checkedExpected :
  ∃ δ : ℝ, 0 < δ ∧ δ < 1/16 ∧
  ∀ (x₀ : V) (R : ℝ), 0 < R →
    Metric.closedBall x₀ R ⊆ {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
    Metric.closedBall x₀ R ⊆ Metric.ball (0 : V) 1 →
    let O := Metric.ball x₀ R
    let muO := (volume : Measure V).restrict O
    ∀ (r : ℝ), 0 < r → r < R →
    let D := Metric.ball x₀ r
    let muD := (volume : Measure V).restrict D
    ∀ (H : Fin 4 → Fin 4 → ℕ → Slots O) (X : Fin 4 → ℕ → Slots O),
    let good := fun a : ℕ → Slots O =>
      (∀ n, OrderedWeakJets O 2 (a n)) ∧
      (∀ l : List (Fin 4), l.length ≤ 2 → CauchySeq (fun n => a n l)) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ᵐ x ∂muO,
        (∀ n, ‖a n [] x‖ ≤ L) ∧ CauchySeq (fun n => a n [] x)
    (∀ s a, good (H s a)) → (∀ s, good (X s)) →
    ∀ U : Set V, IsOpen U → closure O ⊆ U →
    ∀ weight : Fin 4 → V → ℝ, (∀ a, ContDiffOn ℝ ∞ (weight a) U) →
    let F := fun (n : ℕ) (x : V) =>
      (WithLp.toLp 2 (fun p : Fin 3 × Fin 4 =>
        weight p.2 x * ∑ s : Fin 4, ∑ i : Fin 4,
          (H s p.2 n [] x).ofLp (0, i) * (X s n [] x).ofLp (0, i)) : C)
    U ⊆ {z : V | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
    ∀ (G : V → G4) (ε : ℝ), (ε = 1 ∨ ε = -1) → ContDiffOn ℝ ∞ G U →
    (∀ x ∈ U, (G x).PosDef ∧ ∀ i j : Fin 4, |(1 : G4) i j - (G x)⁻¹ i j| ≤ δ) →
    ∀ P : Set V, IsOpen P → closure P ⊆ D →
    ∀ u : ℕ → Slots D, (∀ n, OrderedWeakJets D 1 (u n)) →
    (∀ n, (fun x => ∑ j : Fin 4, signedPrincipal (G x) ε j (u n [j] x)) =ᵐ[muD] F n) →
    CauchySeq (fun n => u n []) →
    ∃ v : ℕ → Slots P, (∀ n, OrderedWeakJets P 3 (v n)) ∧
      (∀ n, ∀ w : List (Fin 4), w.length ≤ 1 →
        (fun x => v n w x) =ᵐ[(volume : Measure V).restrict P] fun x => u n w x) ∧
      ∃ q : Slots P, ∀ w : List (Fin 4), w.length ≤ 3 →
        CauchySeq (fun n => v n w) ∧ Tendsto (fun n => v n w) atTop (𝓝 (q w)) := the_same_signed_residual_gains_its_third_strong_order_from_the_actual_lower_products

end KnotHolonomy.ProofExecution20261113.OriginalTheSameSignedResidualGainsItsThirdStrongOrderFromTheActualLowerProducts
