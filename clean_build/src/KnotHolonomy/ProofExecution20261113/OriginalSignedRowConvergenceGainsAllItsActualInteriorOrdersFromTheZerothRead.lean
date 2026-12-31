import KnotHolonomy.ProofExecution20261113.OriginalSignedPhysicalRowsGiveStrongConvergenceOfTheActualInteriorDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalSignedRowsGiveTheInteriorFirstEstimateWithoutAnyFirstOrderInputOnTheRight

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

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedRowConvergenceGainsAllItsActualInteriorOrdersFromTheZerothRead

/-- The first estimate will use the outer compact set and the closure
of U. The higher estimate will use the inner compact set and the
closure of P. All four compactness claims follow from the original
compact closure, including when P is empty. -/
private theorem choose_two_pairs_of_compact_windows
    (O P : Set V) (hO : IsOpen O) (hcO : IsCompact (closure O))
    (hPO : closure P ⊆ O) :
    ∃ K U H : Set V, IsCompact K ∧ K ⊆ O ∧
      IsOpen U ∧ IsCompact (closure U) ∧ closure U ⊆ interior K ∧
      IsCompact H ∧ H ⊆ U ∧
      IsCompact (closure P) ∧ closure P ⊆ interior H := by
  have hcP : IsCompact (closure P) :=
    hcO.of_isClosed_subset isClosed_closure (hPO.trans subset_closure)
  obtain ⟨X, hX, hPX, hXO⟩ :=
    hcP.exists_isOpen_closure_subset (hO.mem_nhdsSet.mpr hPO)
  obtain ⟨U, hU, hPU, hUX⟩ :=
    hcP.exists_isOpen_closure_subset (hX.mem_nhdsSet.mpr hPX)
  obtain ⟨W, hW, hPW, hWU⟩ :=
    hcP.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hPU)
  have hcX : IsCompact (closure X) :=
    hcO.of_isClosed_subset isClosed_closure (hXO.trans subset_closure)
  have hcU : IsCompact (closure U) :=
    hcX.of_isClosed_subset isClosed_closure (hUX.trans subset_closure)
  have hcW : IsCompact (closure W) :=
    hcU.of_isClosed_subset isClosed_closure (hWU.trans subset_closure)
  exact ⟨closure X, U, closure W, hcX, hXO, hU, hcU,
    hUX.trans hX.subset_interior_closure, hcW, hWU,
    hcP, hPW.trans hW.subset_interior_closure⟩

/-- Pass from two identities of L² representatives to the equation
for the actual L² difference. The first words have a common full
measure set because the direction index is finite. -/
private theorem subtract_actual_rows
    (A : Fin 4 → V → End) (B : V → End) (O : Set V)
    (u t f g : Slots O)
    (hu : (fun x => (∑ j : Fin 4, A j x (u [j] x)) + B x (u [] x))
      =ᵐ[(volume : Measure V).restrict O] fun x => f [] x)
    (ht : (fun x => (∑ j : Fin 4, A j x (t [j] x)) + B x (t [] x))
      =ᵐ[(volume : Measure V).restrict O] fun x => g [] x) :
    (fun x => (∑ j : Fin 4, A j x ((u [j] - t [j]) x)) + B x ((u [] - t []) x))
      =ᵐ[(volume : Measure V).restrict O] fun x => (f [] - g []) x := by
  have hall : ∀ᵐ x ∂((volume : Measure V).restrict O), ∀ j : Fin 4,
      (u [j] - t [j]) x = u [j] x - t [j] x :=
    eventually_all.2 fun j => Lp.coeFn_sub (u [j]) (t [j])
  filter_upwards [hall, Lp.coeFn_sub (u []) (t []),
    Lp.coeFn_sub (f []) (g []), hu, ht] with x hfirst hzero hforcing hux htx
  change (u [] - t []) x = u [] x - t [] x at hzero
  change (f [] - g []) x = f [] x - g [] x at hforcing
  have hsum :
      (∑ j : Fin 4, A j x ((u [j] - t [j]) x)) =
        (∑ j : Fin 4, A j x (u [j] x)) - (∑ j : Fin 4, A j x (t [j] x)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [hfirst j, map_sub]
  rw [hsum, hzero, map_sub, hforcing, ← hux, ← htx]
  exact sub_add_sub_comm _ _ _ _

/-- A single interior constant bounds all differences after restriction.
Only the zero words of the two sequences occur in the upper bound. -/
private theorem first_words_are_cauchy_inside
    (A : Fin 4 → V → End) (B : V → End)
    (O U : Set V) (hcO : IsCompact (closure O)) (hUO : U ⊆ O)
    (D : ℝ)
    (hestimate : ∀ (a : Slots O) (b : Lp C 2 ((volume : Measure V).restrict O)),
      OrderedWeakJets O 1 a →
      ((fun x => (∑ j : Fin 4, A j x (a [j] x)) + B x (a [] x))
        =ᵐ[(volume : Measure V).restrict O] fun x => b x) →
      ∀ w : List (Fin 4), w.length ≤ 1 →
        ‖physicalRestriction O U hUO (a w)‖ ≤ D * (‖a []‖ + ‖b‖))
    (u f : ℕ → Slots O)
    (hu : ∀ n, OrderedWeakJets O 1 (u n))
    (hrow : ∀ n, (fun x => (∑ j : Fin 4, A j x (u n [j] x)) + B x (u n [] x))
      =ᵐ[(volume : Measure V).restrict O] fun x => f n [] x)
    (hcu : CauchySeq (fun n => u n []))
    (hcf : CauchySeq (fun n => f n [])) :
    ∀ w : List (Fin 4), w.length ≤ 1 →
      CauchySeq (fun n => physicalRestriction O U hUO (u n w)) := by
  intro w hw
  let upper : ℕ × ℕ → ℝ := fun p =>
    D * (dist (u p.1 []) (u p.2 []) + dist (f p.1 []) (f p.2 []))
  have hsmall : Tendsto upper atTop (𝓝 0) := by
    have h₁ := cauchySeq_iff_tendsto_dist_atTop_0.mp hcu
    have h₂ := cauchySeq_iff_tendsto_dist_atTop_0.mp hcf
    simpa only [add_zero, mul_zero] using
      (tendsto_const_nhds (x := D)).mul (h₁.add h₂)
  have hdiff (n m : ℕ) :
      ‖physicalRestriction O U hUO (u n w - u m w)‖ ≤
        D * (‖u n [] - u m []‖ + ‖f n [] - f m []‖) := by
    let a : Slots O := fun i => u n i - u m i
    have ha : OrderedWeakJets O 1 a :=
      same_original_physical_weak_jets_subtract_at_the_current_order
        O hcO 1 (u n) (u m) (hu n) (hu m)
    have heq := subtract_actual_rows A B O
      (u n) (u m) (f n) (f m) (hrow n) (hrow m)
    exact hestimate a (f n [] - f m []) ha heq w hw
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := (0 : ℝ))) hsmall ?_ ?_
  · intro p
    exact dist_nonneg
  · intro p
    change dist (physicalRestriction O U hUO (u p.1 w))
      (physicalRestriction O U hUO (u p.2 w)) ≤
      D * (dist (u p.1 []) (u p.2 []) + dist (f p.1 []) (f p.2 []))
    rw [dist_eq_norm, ← map_sub, dist_eq_norm, dist_eq_norm]
    exact hdiff p.1 p.2

/-- The restricted representatives still solve the equation with
the very same coefficients. No derivative of a cutoff occurs. -/
private theorem restrict_signed_equation
    (A : Fin 4 → V → End) (B : V → End)
    (O U : Set V) (hUO : U ⊆ O)
    (u f : Slots O)
    (hrow : (fun x => (∑ j : Fin 4, A j x (u [j] x)) + B x (u [] x))
      =ᵐ[(volume : Measure V).restrict O] fun x => f [] x) :
    (fun x => (∑ j : Fin 4, A j x (physicalRestriction O U hUO (u [j]) x)) +
      B x (physicalRestriction O U hUO (u []) x))
      =ᵐ[(volume : Measure V).restrict U]
      fun x => physicalRestriction O U hUO (f []) x := by
  have hlocal : (fun x => (∑ j : Fin 4, A j x (u [j] x)) + B x (u [] x))
      =ᵐ[(volume : Measure V).restrict U] fun x => f [] x :=
    hrow.filter_mono (ae_mono (Measure.restrict_mono hUO le_rfl))
  have hfirst : ∀ᵐ x ∂((volume : Measure V).restrict U), ∀ j : Fin 4,
      physicalRestriction O U hUO (u [j]) x = u [j] x :=
    eventually_all.2 fun j =>
      same_physical_restriction_has_the_literal_read O U hUO (u [j])
  filter_upwards [hlocal, hfirst,
    same_physical_restriction_has_the_literal_read O U hUO (u []),
    same_physical_restriction_has_the_literal_read O U hUO (f [])]
    with x hrowx hdx hux hfx
  have hsum :
      (∑ j : Fin 4, A j x (physicalRestriction O U hUO (u [j]) x)) =
      ∑ j : Fin 4, A j x (u [j] x) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [hdx j]
  rw [hsum, hux, hfx]
  exact hrowx

/-- Restriction on the forcing side is a fixed continuous linear
map for each ordered word, including the empty word at order zero. -/
private theorem restrict_forcing_convergence
    (O U : Set V) (hUO : U ⊆ O) (r : ℕ)
    (f : ℕ → Slots O)
    (hcf : ∀ w : List (Fin 4), w.length ≤ r → CauchySeq (fun n => f n w)) :
    ∀ w : List (Fin 4), w.length ≤ r →
      CauchySeq (fun n => physicalRestriction O U hUO (f n w)) := by
  intro w hw
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (hcf w hw)
  have hcont := (physicalRestriction O U hUO).continuous.tendsto z
  exact (hcont.comp hz).cauchySeq

theorem zero_order_solution_convergence_and_the_actual_forcing_words_give_strong_convergence_of_every_next_interior_jet :
  ∀ (ε : ℝ), (ε = 1 ∨ ε = -1) →
    ∀ (A : Fin 4 → V → End) (B : V → End),
    let lattice := fun n : Fin 4 → ℤ => (WithLp.toLp 2 (fun j => (2 * Real.pi) * (n j : ℝ)) : V)
    (∀ j, ContDiff ℝ ∞ (A j)) → (∀ j n x, A j (x + lattice n) = A j x) →
    ContDiff ℝ ∞ B → (∀ n x, B (x + lattice n) = B x) →
    (∀ j x, ‖A j x - signedPrincipal (1 : Matrix (Fin 4) (Fin 4) ℝ) ε j‖ ≤ (1/16 : ℝ)) →
    ∀ (O P : Set V), IsOpen O → IsCompact (closure O) →
    O ⊆ {z : V | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi} →
    IsOpen P → closure P ⊆ O → ∀ r : ℕ,
    ∀ (u f : ℕ → Slots O),
    (∀ n, OrderedWeakJets O 1 (u n)) → (∀ n, OrderedWeakJets O r (f n)) →
    (∀ n, (fun x => (∑ j : Fin 4, A j x (u n [j] x)) + B x (u n [] x)) =ᵐ[(volume : Measure V).restrict O]
      fun x => f n [] x) →
    CauchySeq (fun n => u n []) →
    (∀ w : List (Fin 4), w.length ≤ r → CauchySeq (fun n => f n w)) →
    ∃ v : ℕ → Slots P, (∀ n, OrderedWeakJets P (r+1) (v n)) ∧
      (∀ n, ∀ w : List (Fin 4), w.length ≤ 1 →
        (fun x => v n w x) =ᵐ[(volume : Measure V).restrict P] fun x => u n w x) ∧
      ∃ q : Slots P, ∀ w : List (Fin 4), w.length ≤ r+1 →
        CauchySeq (fun n => v n w) ∧ Tendsto (fun n => v n w) atTop (𝓝 (q w)) := by
  intro ε hε A B lattice hA hAp hB hBp hsmall
  intro O P hO hcO hbox hP hPO r u f hu hf hrow hcu hcf
  obtain ⟨K, U, H, hK, hKO, hU, hcU, hUK, hH, hHU, hcP, hPH⟩ :=
    choose_two_pairs_of_compact_windows O P hO hcO hPO
  have hUO : U ⊆ O :=
    subset_closure.trans (hUK.trans (interior_subset.trans hKO))
  have hPU : P ⊆ U :=
    subset_closure.trans (hPH.trans (interior_subset.trans hHU))
  have hboxU : U ⊆ {z : V | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi} :=
    hUO.trans hbox

  -- Obtain a uniform estimate before taking any differences.
  obtain ⟨D, _, hestimate⟩ :=
    the_interior_first_rows_of_the_original_signed_solution_are_controlled_by_its_two_zero_order_reads
      ε hε A B hA hAp hB hBp hsmall
      O K (closure U) U hO hcO hbox hK hKO hcU hUK hU subset_closure
  let a : ℕ → Slots U := fun n w => physicalRestriction O U hUO (u n w)
  let b : ℕ → Slots U := fun n w => physicalRestriction O U hUO (f n w)
  have hca : ∀ w : List (Fin 4), w.length ≤ 1 → CauchySeq (fun n => a n w) :=
    first_words_are_cauchy_inside A B O U hcO hUO D hestimate
      u f hu hrow hcu (hcf [] (Nat.zero_le r))
  have hcb : ∀ w : List (Fin 4), w.length ≤ r → CauchySeq (fun n => b n w) :=
    restrict_forcing_convergence O U hUO r f hcf

  -- Keep the original weak words on U on both sides of the row.
  have ha (n : ℕ) : OrderedWeakJets U 1 (a n) :=
    same_actual_ordered_weak_jets_restrict_to_the_smaller_patch
      O U hUO 1 (u n) (hu n)
  have hb (n : ℕ) : OrderedWeakJets U r (b n) :=
    same_actual_ordered_weak_jets_restrict_to_the_smaller_patch
      O U hUO r (f n) (hf n)
  have heq (n : ℕ) :
      (fun x => (∑ j : Fin 4, A j x (a n [j] x)) + B x (a n [] x))
        =ᵐ[(volume : Measure V).restrict U] fun x => b n [] x :=
    restrict_signed_equation A B O U hUO (u n) (f n) (hrow n)

  -- Apply higher convergence inside U, with the same order r.
  obtain ⟨v, hv, hread, hlimit⟩ :=
    the_same_signed_row_has_all_its_interior_derivatives_strongly_convergent_with_the_original_low_order_slots
      ε hε A B hA hAp hB hBp hsmall
      U H (closure P) P hU hcU hboxU hH hHU hcP hPH hP subset_closure
      r a b ha hb heq hca hcb
  refine ⟨v, hv, ?_, hlimit⟩
  intro n w hw
  have hreadU : (fun x => a n w x) =ᵐ[(volume : Measure V).restrict U]
      fun x => u n w x :=
    same_physical_restriction_has_the_literal_read O U hUO (u n w)
  have hreadP : (fun x => a n w x) =ᵐ[(volume : Measure V).restrict P]
      fun x => u n w x :=
    hreadU.filter_mono (ae_mono (Measure.restrict_mono hPU le_rfl))
  exact (hread n w hw).trans hreadP

end KnotHolonomy.ProofExecution20261113.OriginalSignedRowConvergenceGainsAllItsActualInteriorOrdersFromTheZerothRead
