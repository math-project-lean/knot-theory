import KnotHolonomy.ProofExecution20261113.OriginalOneSubsequenceMakesTheFiniteActualComplexGraphSlotsCauchy

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8000000

open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4 firstWeakJet)
open Set Filter MeasureTheory
open scoped ContDiff InnerProductSpace _root_.Topology ENNReal
open OriginalOneSubsequenceMakesTheFiniteActualComplexGraphSlotsCauchy
  (one_subsequence_makes_the_finite_actual_complex_graph_slots_cauchy)

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameCompactThirdJetControlsAllLowerReflectedQuaternionReadings

/-- Each tag records an actual lower jet together with the next four
slots. The highest jet enters only as the derivative of the second. -/
theorem the_same_compact_third_jet_controls_all_lower_reflected_quaternion_readings :
  ∀ (_split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
    (K : Set E4) (B : ℝ), IsCompact K → 0 ≤ B →
  ∀ (w : ℕ → Fin 4 → E4 → C4)
    (U₁ : ℕ → Fin 4 → Fin 4 → E4 → C4)
    (D₂ : ℕ → Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (Q : ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4),
  let good := fun v : E4 → C4 =>
    Function.support v ⊆ K ∧ MemLp v 2 volume ∧ (eLpNorm v 2 volume).toReal ≤ B
  (∀ n l, good (w n l)) →
  (∀ n l j, good (U₁ n l j) ∧ firstWeakJet (w n l) (U₁ n l j) j) →
  (∀ n l j k, good (D₂ n l j k) ∧ firstWeakJet (U₁ n l j) (D₂ n l j k) k) →
  (∀ n l j k i, good (Q n l j k i) ∧ firstWeakJet (D₂ n l j k) (Q n l j k i) i) →
  ∃ σ : ℕ → ℕ, StrictMono σ ∧
    let compactRow := fun v : ℕ → E4 → C4 =>
      (∃ F : ℕ → Lp C4 2 (volume : Measure E4),
        (∀ n, (fun z => F n z) =ᵐ[volume] v (σ n)) ∧ CauchySeq F) ∧
      (∀ᵐ z ∂(volume : Measure E4), CauchySeq (fun n => v (σ n) z))
    (∀ l, compactRow (fun n => w n l)) ∧
    (∀ l j, compactRow (fun n => U₁ n l j)) ∧
    (∀ l j k, compactRow (fun n => D₂ n l j k)) := by
  intro split K B hK hB w U₁ D₂ Q good hw hU hD hQ
  let I := Fin 4 ⊕ ((Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4 × Fin 4))
  let f : ℕ → I → E4 → C4 := fun n =>
    Sum.elim (w n) (Sum.elim
      (fun p => U₁ n p.1 p.2)
      (fun p => D₂ n p.1 p.2.1 p.2.2))
  let g : ℕ → I → Fin 4 → E4 → C4 := fun n =>
    Sum.elim (U₁ n) (Sum.elim
      (fun p => D₂ n p.1 p.2)
      (fun p => Q n p.1 p.2.1 p.2.2))
  have hgraph (n : ℕ) (a : I) :
      good (f n a) ∧ ∀ i, good (g n a i) ∧ firstWeakJet (f n a) (g n a i) i := by
    rcases a with l | (⟨l, j⟩ | ⟨l, j, k⟩)
    · exact ⟨hw n l, hU n l⟩
    · exact ⟨(hU n l j).1, hD n l j⟩
    · exact ⟨(hD n l j k).1, hQ n l j k⟩
  obtain ⟨σ, hs, hall⟩ :=
    one_subsequence_makes_the_finite_actual_complex_graph_slots_cauchy
      split K B hK hB I f g hgraph
  refine ⟨σ, hs, ?_⟩
  intro compactRow
  exact ⟨fun l => hall (.inl l),
    fun l j => hall (.inr (.inl (l, j))),
    fun l j k => hall (.inr (.inr (l, j, k)))⟩

private theorem checkedExpected :
  ∀ (_split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
    (K : Set E4) (B : ℝ), IsCompact K → 0 ≤ B →
  ∀ (w : ℕ → Fin 4 → E4 → C4)
    (U₁ : ℕ → Fin 4 → Fin 4 → E4 → C4)
    (D₂ : ℕ → Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (Q : ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4),
  let good := fun v : E4 → C4 =>
    Function.support v ⊆ K ∧ MemLp v 2 volume ∧ (eLpNorm v 2 volume).toReal ≤ B
  (∀ n l, good (w n l)) →
  (∀ n l j, good (U₁ n l j) ∧ firstWeakJet (w n l) (U₁ n l j) j) →
  (∀ n l j k, good (D₂ n l j k) ∧ firstWeakJet (U₁ n l j) (D₂ n l j k) k) →
  (∀ n l j k i, good (Q n l j k i) ∧ firstWeakJet (D₂ n l j k) (Q n l j k i) i) →
  ∃ σ : ℕ → ℕ, StrictMono σ ∧
    let compactRow := fun v : ℕ → E4 → C4 =>
      (∃ F : ℕ → Lp C4 2 (volume : Measure E4),
        (∀ n, (fun z => F n z) =ᵐ[volume] v (σ n)) ∧ CauchySeq F) ∧
      (∀ᵐ z ∂(volume : Measure E4), CauchySeq (fun n => v (σ n) z))
    (∀ l, compactRow (fun n => w n l)) ∧
    (∀ l j, compactRow (fun n => U₁ n l j)) ∧
    (∀ l j k, compactRow (fun n => D₂ n l j k)) := the_same_compact_third_jet_controls_all_lower_reflected_quaternion_readings

end KnotHolonomy.ProofExecution20261113.OriginalTheSameCompactThirdJetControlsAllLowerReflectedQuaternionReadings
