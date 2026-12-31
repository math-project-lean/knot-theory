import KnotHolonomy.ProofExecution20261113.OriginalSignedRowConvergenceGainsAllItsActualInteriorOrdersFromTheZerothRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (End signedPrincipal)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain (Words)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
open OriginalASDMeasuredPRO002SignedLocalSmoothGain (same_actual_signed_periodic_coefficients_raise_their_original_local_weak_order)
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators
set_option maxHeartbeats 78000000
set_option synthInstance.maxHeartbeats 1600000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalPhysicalSignedRowsGiveActualInteriorDifferenceEstimatesAtEveryOrder
set_option maxHeartbeats 96000000
open OriginalSignedPhysicalRowsGiveStrongConvergenceOfTheActualInteriorDerivatives OriginalSignedRowsGiveTheInteriorFirstEstimateWithoutAnyFirstOrderInputOnTheRight
set_option maxHeartbeats 141000000
set_option maxRecDepth 52000
open OriginalSignedRowConvergenceGainsAllItsActualInteriorOrdersFromTheZerothRead
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (G4)
open OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension (same_retained_inverse_gram_smallness_gives_its_signed_periodic_coefficients)
open scoped Matrix.Norms.Elementwise
set_option maxHeartbeats 169000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedPhysicalHodgeRowsWithZerothReadAndForcingConvergeInEveryHigherInteriorSlot

/-- The plateau is chosen on the entire compact closure. Each point
of the solution domain therefore lies both in the closed coordinate
box and in the set where the cutoff takes its exact value one. -/
private theorem domain_and_plateau
    (U O : Set V) (θ : V → ℝ)
    (hbox : U ⊆ {z : V | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi})
    (hOU : closure O ⊆ U)
    (hθ : closure O ⊆ interior {x : V | θ x = 1}) :
    ∀ x ∈ O, (∀ i : Fin 4, x.ofLp i ∈ Icc (-Real.pi) Real.pi) ∧ θ x = 1 := by
  intro x hx
  have hx' : x ∈ closure O := subset_closure hx
  have hxOne : x ∈ {z : V | θ z = 1} := interior_subset (hθ hx')
  refine ⟨?_, hxOne⟩
  intro i
  have hi := hbox (hOU hx') i
  exact ⟨hi.1.le, hi.2.le⟩

/-- Restore the original sign and metric in the upper coefficients
of the periodic equation. -/
private theorem recover_principal_on_domain
    (O : Set V) (g : V → G4) (ε : ℝ)
    (θ : V → ℝ) (A : Fin 4 → V → End)
    (hθ : ∀ x ∈ O, (∀ i : Fin 4, x.ofLp i ∈ Icc (-Real.pi) Real.pi) ∧ θ x = 1)
    (hA : ∀ x : V, (∀ i : Fin 4, x.ofLp i ∈ Icc (-Real.pi) Real.pi) →
      ∀ j, A j x = signedPrincipal 1 ε j +
        θ x • (signedPrincipal (g x) ε j - signedPrincipal 1 ε j)) :
    ∀ x ∈ O, ∀ j, A j x = signedPrincipal (g x) ε j := by
  intro x hx j
  obtain ⟨hbox, hone⟩ := hθ x hx
  rw [hA x hbox j, hone, one_smul, add_comm, sub_add_cancel]

/-- The forcing already contains all lower terms. Taking zero as the
independent lower coefficient leaves its actual representative intact. -/
private theorem same_forcing_for_periodic_row
    (O : Set V) (hO : IsOpen O) (g : V → G4) (ε : ℝ)
    (A : Fin 4 → V → End)
    (hA : ∀ x ∈ O, ∀ j, A j x = signedPrincipal (g x) ε j)
    (u f : Slots O)
    (heq : (fun x => ∑ j : Fin 4, signedPrincipal (g x) ε j (u [j] x))
      =ᵐ[(volume : Measure V).restrict O] fun x => f [] x) :
    (fun x => (∑ j : Fin 4, A j x (u [j] x)) + (0 : End) (u [] x))
      =ᵐ[(volume : Measure V).restrict O] fun x => f [] x := by
  filter_upwards [ae_restrict_mem hO.measurableSet, heq] with x hx hfx
  have hsum :
      (∑ j : Fin 4, A j x (u [j] x)) =
      ∑ j : Fin 4, signedPrincipal (g x) ε j (u [j] x) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [hA x hx j]
  rw [hsum]
  change (∑ j : Fin 4, signedPrincipal (g x) ε j (u [j] x)) + 0 = f [] x
  rw [add_zero]
  exact hfx

theorem the_actual_signed_metric_row_gives_strong_local_convergence_from_the_original_zeroth_and_forcing_words :
  ∃ δ : ℝ, 0 < δ ∧ δ < 1/16 ∧
    ∀ (U O P : Set V) (g : V → G4) (ε : ℝ),
    IsOpen U → U ⊆ {z : V | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
    (ε = 1 ∨ ε = -1) → ContDiffOn ℝ ∞ g U →
    (∀ x ∈ U, (g x).PosDef ∧ ∀ i j : Fin 4, |(1 : G4) i j - (g x)⁻¹ i j| ≤ δ) →
    IsOpen O → IsCompact (closure O) → closure O ⊆ U →
    IsOpen P → closure P ⊆ O → ∀ r : ℕ,
    ∀ (u f : ℕ → Slots O),
    (∀ n, OrderedWeakJets O 1 (u n)) → (∀ n, OrderedWeakJets O r (f n)) →
    (∀ n, (fun x => ∑ j : Fin 4, signedPrincipal (g x) ε j (u n [j] x)) =ᵐ[(volume : Measure V).restrict O]
      fun x => f n [] x) →
    CauchySeq (fun n => u n []) →
    (∀ w : List (Fin 4), w.length ≤ r → CauchySeq (fun n => f n w)) →
    ∃ v : ℕ → Slots P, (∀ n, OrderedWeakJets P (r+1) (v n)) ∧
      (∀ n, ∀ w : List (Fin 4), w.length ≤ 1 →
        (fun x => v n w x) =ᵐ[(volume : Measure V).restrict P] fun x => u n w x) ∧
      ∃ q : Slots P, ∀ w : List (Fin 4), w.length ≤ r+1 →
        CauchySeq (fun n => v n w) ∧ Tendsto (fun n => v n w) atTop (𝓝 (q w)) := by
  obtain ⟨δ, hδ, hδsmall, hperiodize⟩ :=
    same_retained_inverse_gram_smallness_gives_its_signed_periodic_coefficients
  refine ⟨δ, hδ, hδsmall, ?_⟩
  intro U O P g ε hU hbox hε hg hgram hO hcO hOU hP hPO
  let κ : Fin 3 → Fin 3 → Fin 3 → ℝ := 0
  let Γ : V → Fin 4 → Fin 4 → Fin 4 → ℝ := fun _ => 0
  let ref : V → Fin 3 → Fin 4 → ℝ := fun _ => 0
  let φ : V → ℝ := fun _ => 1
  have hΓ : ContDiffOn ℝ ∞ Γ U := contDiff_const.contDiffOn
  have href : ContDiffOn ℝ ∞ ref U := contDiff_const.contDiffOn
  have hφ : ContDiffOn ℝ ∞ φ U := contDiff_const.contDiffOn
  have hdata : ∀ x ∈ U, (g x).PosDef ∧
      (∀ i j : Fin 4, |(1 : G4) i j - (g x)⁻¹ i j| ≤ δ) ∧ 0 < φ x := by
    intro x hx
    exact ⟨(hgram x hx).1, (hgram x hx).2, zero_lt_one⟩
  obtain ⟨θ, _, _, _, _, hplateau, A, _, hA, _, hper, hread, hsmall⟩ :=
    hperiodize U (closure O) g ε κ Γ ref φ hU hcO hOU hbox hε
      hg hΓ href hφ hdata
  have hθ := domain_and_plateau U O θ hbox hOU hplateau
  have hexact : ∀ x ∈ O, ∀ j, A j x = signedPrincipal (g x) ε j :=
    recover_principal_on_domain O g ε θ A hθ (fun x hx => (hread x hx).1)
  have hObox : O ⊆ {z : V | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi} :=
    subset_closure.trans (hOU.trans hbox)
  intro r u f hu hf hrow hcu hcf
  have heq (n : ℕ) :
      (fun x => (∑ j : Fin 4, A j x (u n [j] x)) + (0 : End) (u n [] x))
        =ᵐ[(volume : Measure V).restrict O] fun x => f n [] x :=
    same_forcing_for_periodic_row O hO g ε A hexact (u n) (f n) (hrow n)
  exact zero_order_solution_convergence_and_the_actual_forcing_words_give_strong_convergence_of_every_next_interior_jet
    ε hε A (fun _ => 0) hA (fun j n x => (hper n x).1 j)
    contDiff_const (fun _ _ => rfl) hsmall
    O P hO hcO hObox hP hPO r u f hu hf heq hcu hcf

end KnotHolonomy.ProofExecution20261113.OriginalSignedPhysicalHodgeRowsWithZerothReadAndForcingConvergeInEveryHigherInteriorSlot
