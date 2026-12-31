import KnotHolonomy.ProofExecution20261113.OriginalPhysicalSignedRowsGiveActualInteriorDifferenceEstimatesAtEveryOrder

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

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedPhysicalRowsGiveStrongConvergenceOfTheActualInteriorDerivatives

/-- Both projections run through the original sequence independently.
They have the same strong limit in the original physical space. -/
private theorem one_word_difference_vanishes
    (O : Set V) (u : ℕ → Slots O) (w : List (Fin 4))
    (hu : CauchySeq (fun n => u n w)) :
    Tendsto (fun p : ℕ × ℕ => ‖u p.1 w - u p.2 w‖) atTop (𝓝 0) := by
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hu
  have hfst : Tendsto (fun p : ℕ × ℕ => p.1) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have hsnd : Tendsto (fun p : ℕ × ℕ => p.2) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have hleft : Tendsto (fun p : ℕ × ℕ => u p.1 w) atTop (𝓝 z) :=
    hz.comp hfst
  have hright : Tendsto (fun p : ℕ × ℕ => u p.2 w) atTop (𝓝 z) :=
    hz.comp hsnd
  simpa only [sub_self, norm_zero] using (hleft.sub hright).norm

/-- The finite index in the signed estimate bounds the length of the
literal ordered word used by the Cauchy assumption. -/
private theorem all_input_differences_vanish
    (O : Set V) (k : ℕ) (u : ℕ → Slots O)
    (hu : ∀ w : List (Fin 4), w.length ≤ k → CauchySeq (fun n => u n w)) :
    Tendsto (fun p : ℕ × ℕ =>
      ∑ a : Words k, ‖u p.1 (List.ofFn a.2) - u p.2 (List.ofFn a.2)‖)
      atTop (𝓝 0) := by
  let term : Words k → (ℕ × ℕ) → ℝ :=
    fun a p => ‖u p.1 (List.ofFn a.2) - u p.2 (List.ofFn a.2)‖
  have hterm (a : Words k) : Tendsto (term a) atTop (𝓝 0) := by
    have hlen : (List.ofFn a.2).length ≤ k := by
      rw [List.length_ofFn]
      exact Nat.le_of_lt_succ a.1.isLt
    exact one_word_difference_vanishes O u (List.ofFn a.2) (hu _ hlen)
  have hsum := tendsto_finsetSum (f := term) (a := fun _ => (0 : ℝ))
    Finset.univ (fun a _ => hterm a)
  simpa only [Finset.sum_const_zero] using hsum

/-- The same constant works for every pair, so both sums vanish
before choosing a limit for any higher derivative. -/
private theorem higher_word_is_cauchy
    (O P : Set V) (r : ℕ) (u f : ℕ → Slots O)
    (v : ℕ → Slots P) (w : List (Fin 4)) (D : ℝ)
    (hu : ∀ i : List (Fin 4), i.length ≤ 1 → CauchySeq (fun n => u n i))
    (hf : ∀ i : List (Fin 4), i.length ≤ r → CauchySeq (fun n => f n i))
    (hbound : ∀ n m,
      ‖v n w - v m w‖ ≤ D * ((∑ a : Words 1, ‖u n (List.ofFn a.2) - u m (List.ofFn a.2)‖) +
        ∑ a : Words r, ‖f n (List.ofFn a.2) - f m (List.ofFn a.2)‖)) :
    CauchySeq (fun n => v n w) := by
  let upper : ℕ × ℕ → ℝ := fun p =>
    D * ((∑ a : Words 1, ‖u p.1 (List.ofFn a.2) - u p.2 (List.ofFn a.2)‖) +
      ∑ a : Words r, ‖f p.1 (List.ofFn a.2) - f p.2 (List.ofFn a.2)‖)
  have hsmall : Tendsto upper atTop (𝓝 0) := by
    have hU := all_input_differences_vanish O 1 u hu
    have hF := all_input_differences_vanish O r f hf
    simpa only [add_zero, mul_zero] using (tendsto_const_nhds (x := D)).mul (hU.add hF)
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := (0 : ℝ))) hsmall ?_ ?_
  · intro p
    exact dist_nonneg
  · intro p
    change dist (v p.1 w) (v p.2 w) ≤ upper p
    rw [dist_eq_norm]
    exact hbound p.1 p.2

/-- Extend the selected limits by zero on unused slots. No weak jet
or convergence claim is needed above the gain order. -/
private theorem choose_limits_of_available_words
    (P : Set V) (k : ℕ) (v : ℕ → Slots P)
    (hv : ∀ w : List (Fin 4), w.length ≤ k → CauchySeq (fun n => v n w)) :
    ∃ q : Slots P, ∀ w : List (Fin 4), w.length ≤ k →
      CauchySeq (fun n => v n w) ∧ Tendsto (fun n => v n w) atTop (𝓝 (q w)) := by
  classical
  have hlimit (w : List (Fin 4)) (hw : w.length ≤ k) :
      ∃ z, Tendsto (fun n => v n w) atTop (𝓝 z) :=
    cauchySeq_tendsto_of_complete (hv w hw)
  let q : Slots P := fun w =>
    if hw : w.length ≤ k then Classical.choose (hlimit w hw) else 0
  refine ⟨q, ?_⟩
  intro w hw
  refine ⟨hv w hw, ?_⟩
  simp only [q, dite_eq_left hw]
  exact Classical.choose_spec (hlimit w hw)

theorem the_same_signed_row_has_all_its_interior_derivatives_strongly_convergent_with_the_original_low_order_slots :
  ∀ (ε : ℝ), (ε = 1 ∨ ε = -1) →
    ∀ (A : Fin 4 → V → End) (B : V → End),
    let lattice := fun n : Fin 4 → ℤ => (WithLp.toLp 2 (fun j => (2 * Real.pi) * (n j : ℝ)) : V)
    (∀ j, ContDiff ℝ ∞ (A j)) → (∀ j n x, A j (x + lattice n) = A j x) →
    ContDiff ℝ ∞ B → (∀ n x, B (x + lattice n) = B x) →
    (∀ j x, ‖A j x - signedPrincipal (1 : Matrix (Fin 4) (Fin 4) ℝ) ε j‖ ≤ (1/16 : ℝ)) →
    ∀ (O K L P : Set V), IsOpen O → IsCompact (closure O) →
    O ⊆ {z : V | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
    IsCompact K → K ⊆ O → IsCompact L → L ⊆ interior K →
    IsOpen P → P ⊆ L → ∀ r : ℕ,
    ∀ (u f : ℕ → Slots O),
    (∀ n, OrderedWeakJets O 1 (u n)) → (∀ n, OrderedWeakJets O r (f n)) →
    (∀ n, (fun x => (∑ j : Fin 4, A j x (u n [j] x)) + B x (u n [] x)) =ᵐ[(volume : Measure V).restrict O]
      fun x => f n [] x) →
    (∀ w : List (Fin 4), w.length ≤ 1 → CauchySeq (fun n => u n w)) →
    (∀ w : List (Fin 4), w.length ≤ r → CauchySeq (fun n => f n w)) →
    ∃ v : ℕ → Slots P, (∀ n, OrderedWeakJets P (r+1) (v n)) ∧
      (∀ n, ∀ w : List (Fin 4), w.length ≤ 1 →
        (fun x => v n w x) =ᵐ[(volume : Measure V).restrict P] fun x => u n w x) ∧
      ∃ q : Slots P, ∀ w : List (Fin 4), w.length ≤ r+1 →
        CauchySeq (fun n => v n w) ∧ Tendsto (fun n => v n w) atTop (𝓝 (q w)) := by
  classical
  intro ε hε A B lattice hA hAp hB hBp hsmall
  intro O K L P hO hcO hbox hK hKO hL hLK hP hPL r
  intro u f hu hf hrow hcu hcf
  obtain ⟨D, _, hgain⟩ :=
    the_same_signed_row_controls_the_difference_of_every_ordered_physical_derivative_on_the_smaller_open_window
      ε hε A B hA hAp hB hBp hsmall O K L P hO hcO hbox
      hK hKO hL hLK hP hPL r
  obtain ⟨v, hv, hread, _, hdiff⟩ := hgain u f hu hf hrow
  refine ⟨v, hv, hread, ?_⟩
  apply choose_limits_of_available_words P (r+1) v
  intro w hw
  exact higher_word_is_cauchy O P r u f v w D hcu hcf
    (fun n m => hdiff n m w hw)

end KnotHolonomy.ProofExecution20261113.OriginalSignedPhysicalRowsGiveStrongConvergenceOfTheActualInteriorDerivatives
