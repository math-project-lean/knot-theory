import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedBodyAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph

noncomputable section
open Set Filter Function MeasureTheory
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDMeasuredPRO002SignedBodyParametrices
open scoped Topology ContDiff InnerProductSpace BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedAllOrderPeriodicGain

open private BodyE BodyM BodyH FirstGraph firstRead wordGraph wordRead bodyLattice
  bodyDifferential bodyFormalAdjoint word_regularity_from_maximal weak_word_bound from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph
open private adjointLower adjointLower_smooth adjointLower_periodic
  periodicDifferential_integration_by_parts read0_inner_separates from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

/-- These are precisely the original completed periodic ordered-jet graph
and its original zero reader, not a replacement high source. -/
abbrev actualSignedHigherPeriodicGraph (r : ℕ) := wordGraph r

abbrev actualSignedHigherPeriodicZeroRead (r : ℕ) := wordRead r

/-- Both original signed periodic operators gain every finite weak order.
The retained sign is used in the actual maximal-domain call; the unchanged
general ordered-graph induction then applies to those same coefficients. -/
theorem same_actual_signed_primal_and_adjoint_gain_every_finite_periodic_order
    (epsilon : ℝ) (hSign : epsilon = 1 ∨ epsilon = -1)
    (A : Fin 4 → BodyE → BodyM) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hAp : ∀ j n x, A j (x+bodyLattice n) = A j x)
    (B : BodyE → BodyM) (hB : ContDiff ℝ ∞ B)
    (hBp : ∀ n x, B (x+bodyLattice n) = B x)
    (hSmall : ∀ j x, ‖A j x-signedPrincipal (1 : Matrix (Fin 4) (Fin 4) ℝ) epsilon j‖
      ≤ (1/16:ℝ)) :
    let P := bodyDifferential A (fun j => (hA j).continuous) B hB.continuous
    let Q := bodyFormalAdjoint A hA B hB.continuous
    ∀ r : ℕ, ∃ C > (0 : ℝ), ∀ (u : BodyH) (f : actualSignedHigherPeriodicGraph r),
      ((∀ v : FirstGraph, inner ℝ u (Q v) =
          inner ℝ (actualSignedHigherPeriodicZeroRead r f) (firstRead v)) →
        ∃ z : actualSignedHigherPeriodicGraph (r+1),
          actualSignedHigherPeriodicZeroRead (r+1) z = u ∧
            ‖z‖ ≤ C * (‖f‖+‖u‖)) ∧
      ((∀ v : FirstGraph, inner ℝ u (P v) =
          inner ℝ (actualSignedHigherPeriodicZeroRead r f) (firstRead v)) →
        ∃ z : actualSignedHigherPeriodicGraph (r+1),
          actualSignedHigherPeriodicZeroRead (r+1) z = u ∧
            ‖z‖ ≤ C * (‖f‖+‖u‖)) := by
  intro P Q
  have hmax := same_retained_signed_body_operator_has_both_maximal_domains
    epsilon hSign A hA hAp B hB.continuous hSmall
  have hmaxP := fun u f => (hmax u f).1
  let Ast := fun (i : Fin 4) (x : BodyE) => -(A i x).adjoint
  let ad : BodyM →L[ℝ] BodyM := ContinuousLinearMap.adjoint.toContinuousLinearMap
  have hast (i : Fin 4) : ContDiff ℝ ∞ (Ast i) := (ad.contDiff.comp (hA i)).neg
  have hpast : ∀ i n x, Ast i (x+bodyLattice n) = Ast i x := by
    intro i n x
    dsimp only [Ast]
    rw [hAp]
  let Bst := adjointLower A B
  have hbst : ContDiff ℝ ∞ Bst := adjointLower_smooth A hA B hB
  have hpbst : ∀ n x, Bst (x+bodyLattice n) = Bst x :=
    adjointLower_periodic A hA hAp B hBp
  have hQ : bodyDifferential Ast (fun i => (hast i).continuous) Bst hbst.continuous = Q := rfl
  let Qstar := bodyFormalAdjoint Ast hast Bst hbst.continuous
  have hpair := periodicDifferential_integration_by_parts A hA hAp B hB.continuous
  have hpairQ := periodicDifferential_integration_by_parts Ast hast hpast Bst hbst.continuous
  have hstar : Qstar = P := by
    apply ContinuousLinearMap.ext
    intro u
    apply sub_eq_zero.mp
    apply read0_inner_separates
    intro v
    rw [inner_sub_left]
    apply sub_eq_zero.mpr
    have hp := hpair u v
    have hq := hpairQ v u
    change inner ℝ (bodyDifferential Ast (fun i => (hast i).continuous) Bst hbst.continuous v)
      (firstRead u) = inner ℝ (firstRead v) (Qstar u) at hq
    rw [hQ] at hq
    calc
      inner ℝ (Qstar u) (firstRead v) = inner ℝ (firstRead v) (Qstar u) := real_inner_comm _ _
      _ = inner ℝ (Q v) (firstRead u) := hq.symm
      _ = inner ℝ (firstRead u) (Q v) := real_inner_comm _ _
      _ = inner ℝ (P u) (firstRead v) := hp.symm
  have hmaxQ : ∀ u f : BodyH,
      (∀ v : FirstGraph, inner ℝ u (Qstar v) = inner ℝ f (firstRead v)) ↔
        ∃ x : FirstGraph, firstRead x = u ∧
          bodyDifferential Ast (fun i => (hast i).continuous) Bst hbst.continuous x = f := by
    intro u f
    rw [hstar,hQ]
    exact (hmax u f).2
  intro r
  obtain ⟨Cp,hCp,hregP⟩ := weak_word_bound Q r (by
    intro u f hw
    obtain ⟨x,hx,hPx⟩ := (hmaxP u (wordRead r f)).mp hw
    obtain ⟨z,hz⟩ := word_regularity_from_maximal A hA hAp B hB hBp hmaxP r x f hPx
    exact ⟨z,hz.trans hx⟩)
  obtain ⟨Cq,hCq,hregQ⟩ := weak_word_bound P r (by
    intro u f hw
    have hw' : ∀ v : FirstGraph, inner ℝ u (Qstar v) = inner ℝ (wordRead r f) (firstRead v) := by
      rw [hstar]
      exact hw
    obtain ⟨x,hx,hQx⟩ := (hmaxQ u (wordRead r f)).mp hw'
    obtain ⟨z,hz⟩ := word_regularity_from_maximal Ast hast hpast Bst hbst hpbst hmaxQ r x f hQx
    exact ⟨z,hz.trans hx⟩)
  refine ⟨max Cp Cq,hCp.trans_le (le_max_left _ _),?_⟩
  intro u f
  constructor
  · intro hw
    obtain ⟨z,hz,hbound⟩ := hregP u f hw
    exact ⟨z,hz,hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  · intro hw
    obtain ⟨z,hz,hbound⟩ := hregQ u f hw
    exact ⟨z,hz,hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedAllOrderPeriodicGain
