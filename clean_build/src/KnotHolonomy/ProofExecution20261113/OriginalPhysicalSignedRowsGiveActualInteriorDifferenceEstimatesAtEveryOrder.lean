import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedLocalSmoothGain
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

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

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalSignedRowsGiveActualInteriorDifferenceEstimatesAtEveryOrder

/-- On P the zero read of the output is exactly the restricted input.
The nested restriction in the original estimate is retained until we
have compared both measures. -/
private theorem gained_zero_on_open_window
    (O L P : Set V) (hLO : L ⊆ O) (hPL : P ⊆ L) (hPO : P ⊆ O)
    (out u : Slots O)
    (hz : (fun x => out [] x) =ᵐ[((volume : Measure V).restrict O).restrict L]
      fun x => u [] x) :
    physicalRestriction O P hPO (out []) =
      physicalRestriction O P hPO (u []) := by
  have hmeasure :
      (volume : Measure V).restrict P ≤
        ((volume : Measure V).restrict O).restrict L := by
    rw [Measure.restrict_restrict_of_subset hLO]
    exact Measure.restrict_mono hPL le_rfl
  have hzP : (fun x => out [] x) =ᵐ[(volume : Measure V).restrict P]
      fun x => u [] x :=
    ae_mono hmeasure hz
  have hreadOut :=
    same_physical_restriction_has_the_literal_read O P hPO (out [])
  have hreadIn :=
    same_physical_restriction_has_the_literal_read O P hPO (u [])
  exact Lp.ext (hreadOut.trans (hzP.trans hreadIn.symm))

/-- Keep the gain at full order, truncating only for the comparison
with the original first derivatives. -/
private theorem restrict_gained_words
    (O L P : Set V) (hLO : L ⊆ O) (hPL : P ⊆ L)
    (hP : IsOpen P) (hcP : IsCompact (closure P))
    (r : ℕ) (u out : Slots O)
    (hu : OrderedWeakJets O 1 u)
    (hout : OrderedWeakJets O (r+1) out)
    (hz : (fun x => out [] x) =ᵐ[((volume : Measure V).restrict O).restrict L]
      fun x => u [] x)
    (bound : ℝ)
    (hb : ∀ w : List (Fin 4), w.length ≤ r+1 → ‖out w‖ ≤ bound) :
    ∃ v : Slots P, OrderedWeakJets P (r+1) v ∧
      (∀ w : List (Fin 4), w.length ≤ 1 →
        (fun x => v w x) =ᵐ[(volume : Measure V).restrict P] fun x => u w x) ∧
      ∀ w : List (Fin 4), w.length ≤ r+1 → ‖v w‖ ≤ bound := by
  have hPO : P ⊆ O := hPL.trans hLO
  let v : Slots P := fun w => physicalRestriction O P hPO (out w)
  let original : Slots P := fun w => physicalRestriction O P hPO (u w)
  have hv : OrderedWeakJets P (r+1) v :=
    same_actual_ordered_weak_jets_restrict_to_the_smaller_patch
      O P hPO (r+1) out hout
  have horiginal : OrderedWeakJets P 1 original :=
    same_actual_ordered_weak_jets_restrict_to_the_smaller_patch
      O P hPO 1 u hu
  have hvFirst : OrderedWeakJets P 1 v :=
    same_original_ordered_weak_jets_restrict_in_order
      P 1 (r+1) (Nat.succ_le_succ (Nat.zero_le r)) v hv
  have hzero : v [] = original [] :=
    gained_zero_on_open_window O L P hLO hPL hPO out u hz
  have hfirst : ∀ w : List (Fin 4), w.length ≤ 1 → v w = original w :=
    same_original_zero_read_determines_every_available_physical_weak_word
      P hP hcP 1 v original hvFirst horiginal hzero
  refine ⟨v, hv, ?_, ?_⟩
  · intro w hw
    rw [hfirst w hw]
    exact same_physical_restriction_has_the_literal_read O P hPO (u w)
  · intro w hw
    have hnorm : ‖physicalRestriction O P hPO‖ ≤ 1 :=
      same_physical_restriction_is_norm_nonincreasing O P hPO
    calc
      ‖v w‖ ≤ ‖physicalRestriction O P hPO‖ * ‖out w‖ :=
        (physicalRestriction O P hPO).le_opNorm (out w)
      _ ≤ 1 * ‖out w‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ = ‖out w‖ := one_mul _
      _ ≤ bound := hb w hw

/-- Subtraction takes place in L². To subtract the row equations we
first read the four first-order differences on one common full set. -/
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

/-- A second application of gain may have made a different choice of
representative. At order zero it agrees with the difference, which
determines all higher words on the open window. -/
private theorem identify_gained_difference
    (O P : Set V) (hPO : P ⊆ O) (hP : IsOpen P)
    (hcP : IsCompact (closure P)) (k : ℕ)
    (u t : Slots O) (v s z : Slots P)
    (hv : OrderedWeakJets P k v) (hs : OrderedWeakJets P k s)
    (hz : OrderedWeakJets P k z)
    (hv0 : (fun x => v [] x) =ᵐ[(volume : Measure V).restrict P] fun x => u [] x)
    (hs0 : (fun x => s [] x) =ᵐ[(volume : Measure V).restrict P] fun x => t [] x)
    (hz0 : (fun x => z [] x) =ᵐ[(volume : Measure V).restrict P]
      fun x => (u [] - t []) x) :
    ∀ w : List (Fin 4), w.length ≤ k → v w - s w = z w := by
  let diff : Slots P := fun w => v w - s w
  have hd : OrderedWeakJets P k diff :=
    same_original_physical_weak_jets_subtract_at_the_current_order
      P hcP k v s hv hs
  have hmeasure :
      (volume : Measure V).restrict P ≤ (volume : Measure V).restrict O :=
    Measure.restrict_mono hPO le_rfl
  have hread : ∀ᵐ x ∂((volume : Measure V).restrict P),
      (u [] - t []) x = u [] x - t [] x :=
    ae_mono hmeasure (Lp.coeFn_sub (u []) (t []))
  have hzero : diff [] = z [] := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (v []) (s []), hv0, hs0, hz0, hread]
      with x hsub hvx hsx hzx hx
    change (v [] - s []) x = v [] x - s [] x at hsub
    change (v [] - s []) x = z [] x
    rw [hsub, hvx, hsx, hzx, hx]
  exact same_original_zero_read_determines_every_available_physical_weak_word
    P hP hcP k diff z hd hz hzero

theorem the_same_signed_row_controls_the_difference_of_every_ordered_physical_derivative_on_the_smaller_open_window :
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
    ∃ D : ℝ, 0 < D ∧
    ∀ (u f : ℕ → Slots O),
    (∀ n, OrderedWeakJets O 1 (u n)) → (∀ n, OrderedWeakJets O r (f n)) →
    (∀ n, (fun x => (∑ j : Fin 4, A j x (u n [j] x)) + B x (u n [] x)) =ᵐ[(volume : Measure V).restrict O]
      fun x => f n [] x) →
    ∃ v : ℕ → Slots P, (∀ n, OrderedWeakJets P (r+1) (v n)) ∧
      (∀ n, ∀ w : List (Fin 4), w.length ≤ 1 →
        (fun x => v n w x) =ᵐ[(volume : Measure V).restrict P] fun x => u n w x) ∧
      (∀ n (w : List (Fin 4)), w.length ≤ r+1 →
        ‖v n w‖ ≤ D * ((∑ a : Words 1, ‖u n (List.ofFn a.2)‖) +
          ∑ a : Words r, ‖f n (List.ofFn a.2)‖)) ∧
      ∀ n m (w : List (Fin 4)), w.length ≤ r+1 →
        ‖v n w - v m w‖ ≤ D * ((∑ a : Words 1, ‖u n (List.ofFn a.2) - u m (List.ofFn a.2)‖) +
          ∑ a : Words r, ‖f n (List.ofFn a.2) - f m (List.ofFn a.2)‖) := by
  classical
  intro ε hε A B lattice hA hAp hB hBp hsmall
  intro O K L P hO hcO hbox hK hKO hL hLK hP hPL r
  have hLO : L ⊆ O := hLK.trans (interior_subset.trans hKO)
  have hPO : P ⊆ O := hPL.trans hLO
  have hclosure : closure P ⊆ L := closure_minimal hPL hL.isClosed
  have hcP : IsCompact (closure P) := hL.of_isClosed_subset isClosed_closure hclosure
  obtain ⟨D, hD, gain⟩ :=
    same_actual_signed_periodic_coefficients_raise_their_original_local_weak_order
      ε hε A hA hAp B hB hBp hsmall O hO hcO hbox K L hK hKO hL hLK r
  refine ⟨D, hD, ?_⟩
  intro u f hu hf hrow
  -- Both uses of the local estimate below share this one constant.
  have localGain (a b : Slots O)
      (ha : OrderedWeakJets O 1 a)
      (hb : OrderedWeakJets O r b)
      (heq : (fun x => (∑ j : Fin 4, A j x (a [j] x)) + B x (a [] x))
        =ᵐ[(volume : Measure V).restrict O] fun x => b [] x) :
      ∃ y : Slots P, OrderedWeakJets P (r+1) y ∧
        (∀ w : List (Fin 4), w.length ≤ 1 →
          (fun x => y w x) =ᵐ[(volume : Measure V).restrict P] fun x => a w x) ∧
        ∀ w : List (Fin 4), w.length ≤ r+1 →
          ‖y w‖ ≤ D * ((∑ i : Words 1, ‖a (List.ofFn i.2)‖) +
            ∑ i : Words r, ‖b (List.ofFn i.2)‖) := by
    obtain ⟨out, hout, hz, hbound⟩ := gain a b ha hb heq
    exact restrict_gained_words O L P hLO hPL hP hcP r a out ha hout hz
      (D * ((∑ i : Words 1, ‖a (List.ofFn i.2)‖) +
        ∑ i : Words r, ‖b (List.ofFn i.2)‖)) hbound
  choose v hv hread hnorm using fun n =>
    localGain (u n) (f n) (hu n) (hf n) (hrow n)
  refine ⟨v, hv, hread, hnorm, ?_⟩
  intro n m w hw
  let du : Slots O := fun i => u n i - u m i
  let df : Slots O := fun i => f n i - f m i
  have hdu : OrderedWeakJets O 1 du :=
    same_original_physical_weak_jets_subtract_at_the_current_order
      O hcO 1 (u n) (u m) (hu n) (hu m)
  have hdf : OrderedWeakJets O r df :=
    same_original_physical_weak_jets_subtract_at_the_current_order
      O hcO r (f n) (f m) (hf n) (hf m)
  have hdiff :
      (fun x => (∑ j : Fin 4, A j x (du [j] x)) + B x (du [] x))
        =ᵐ[(volume : Measure V).restrict O] fun x => df [] x :=
    subtract_actual_rows A B O (u n) (u m) (f n) (f m) (hrow n) (hrow m)
  obtain ⟨z, hz, hzread, hznorm⟩ := localGain du df hdu hdf hdiff
  have hzero : ([] : List (Fin 4)).length ≤ 1 := Nat.zero_le _
  have heq : v n w - v m w = z w :=
    identify_gained_difference O P hPO hP hcP (r+1)
      (u n) (u m) (v n) (v m) z (hv n) (hv m) hz
      (hread n [] hzero) (hread m [] hzero) (hzread [] hzero) w hw
  rw [heq]
  exact hznorm w hw

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalSignedRowsGiveActualInteriorDifferenceEstimatesAtEveryOrder
