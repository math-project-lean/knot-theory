import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryRoughConnectionRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff ENNReal InnerProductSpace BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherOrdinaryRoughConnectionRows
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
open private lp_sum_ae from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalPrimalBodyAndPeriodicGraphAreTheSame
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryReferenceForcing
abbrev C := EuclideanSpace ℝ (Fin 3 × Fin 4)

/-- The same rough row is moved to the same smooth-reference row by subtracting
exactly its four literal kappa products.  The source words and actual target
forcing stay fixed.  A later consumer supplies the product weak jets from the
original H^s coefficient, s>=4, and current H^k source, k<s. -/
theorem same_actual_rough_row_has_the_same_reference_forcing_at_the_current_order
    (O : Set V) (hCO : IsCompact (closure O)) (k : ℕ)
    (κ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (Γ : V → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Aref : V → Fin 3 → Fin 4 → ℝ)
    (Aprincipal : Fin 4 → V → End) (weightDerivative : V → Fin 4 → ℝ)
    (t : V → ℝ) (a : V → C) (u forcing : Slots O)
    (product : Fin 4 → Slots O)
    (hForcing : OrderedWeakJets O k forcing)
    (hProducts : ∀ j, OrderedWeakJets O k (product j))
    (hProductZero : ∀ j, (fun x => product j [] x) =ᵐ[(volume : Measure V).restrict O]
      fun x => t x • Aprincipal j x (connectionAction κ j (a x) (u [] x)))
    (hActualRow : (fun x => forcing [] x) =ᵐ[(volume : Measure V).restrict O] fun x =>
      (∑ j : Fin 4, Aprincipal j x (u [j] x)) +
        (∑ j : Fin 4, (Aprincipal j x).comp
          (Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
              (covariantMatrix κ (Γ x) (fun c i => Aref x c i + t x * a x (c,i)) j) +
            weightDerivative x j • ContinuousLinearMap.id ℝ C)) (u [] x)) :
    ∃ rhs : Slots O, OrderedWeakJets O k rhs ∧
      (∀ word, rhs word = forcing word - ∑ j : Fin 4, product j word) ∧
      ((fun x => (∑ j : Fin 4, Aprincipal j x (u [j] x)) +
        (∑ j : Fin 4, (Aprincipal j x).comp
          (Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (covariantMatrix κ (Γ x) (Aref x) j) +
            weightDerivative x j • ContinuousLinearMap.id ℝ C)) (u [] x))
        =ᵐ[(volume : Measure V).restrict O] fun x => rhs [] x) := by
  classical
  let products : Slots O := fun word => ∑ j : Fin 4, product j word
  have hSumWeak : OrderedWeakJets O k products :=
    same_finite_sum_of_original_twelve_coordinate_weak_jets O hCO k product hProducts
  let rhs : Slots O := fun word => forcing word - products word
  refine ⟨rhs,same_original_physical_weak_jets_subtract_at_the_current_order
    O hCO k forcing products hForcing hSumWeak,fun _ => rfl,?_⟩
  have hAll : ∀ᵐ x ∂((volume : Measure V).restrict O), ∀ j : Fin 4,
      product j [] x = t x • Aprincipal j x (connectionAction κ j (a x) (u [] x)) :=
    eventually_all.2 hProductZero
  filter_upwards [hActualRow,hAll,lp_sum_ae Finset.univ (fun j : Fin 4 => product j []),
    Lp.coeFn_sub (forcing []) (products [])] with x hRow hProducts hSum hSub
  change (forcing [] - products []) x = _ at hSub
  change _ = (forcing [] - products []) x
  rw [hSub,Pi.sub_apply]
  have hProdRead : products [] x =
      t x • (∑ j : Fin 4, (Aprincipal j x).comp (connectionAction κ j (a x))) (u [] x) := by
    change (∑ j : Fin 4, product j []) x = _
    rw [hSum]
    simp only [hProducts,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,
      Finset.smul_sum]
  have hLower := congrArg (fun M : End => M (u [] x))
    (same_rough_lower_rows_equal_the_same_reference_plus_literal_zero_order_product
      κ (Γ x) (Aref x) (fun j => Aprincipal j x) (weightDerivative x) (t x) (a x))
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply] at hLower
  rw [hRow,hProdRead,hLower]
  abel

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryReferenceForcing
