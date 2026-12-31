import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002HigherCompatibility
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002HigherSeries

noncomputable section
open Set Function MeasureTheory
open scoped Topology BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

/-- The literal low-jet hypotheses in PRO002 identify the constructed high
Hessian with the same low stationary and moving-base Hessian sum. -/
theorem pro002_same_high_hessian_commutes_with_the_literal_low_jets
    {P X Xm Ym U V Ul Vl H N : Type*} [MeasurableSpace P] (μ : Measure P)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Xm] [NormedSpace ℝ Xm]
    [NormedAddCommGroup Ym] [NormedSpace ℝ Ym]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Ul] [NormedSpace ℝ Ul]
    [NormedAddCommGroup Vl] [NormedSpace ℝ Vl]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    (SX : Submodule ℝ Ul) (TY : Submodule ℝ Vl)
    (SXm : Submodule ℝ U) (TYm : Submodule ℝ V)
    (IX : X ≃L[ℝ] SX) (IY : Lp N 2 μ ≃L[ℝ] TY)
    (IXm : Xm ≃L[ℝ] SXm) (IYm : Ym ≃L[ℝ] TYm)
    (value : X →L[ℝ] H) (Zlin : H →L[ℝ] Lp N 2 μ)
    (Hzm HΩm : U →L[ℝ] V)
    (hRange : ∀ x : Xm, (Hzm + HΩm) (IXm x : U) ∈ TYm)
    (lowX : U → Ul) (lowY : V →L[ℝ] Vl)
    (iX : Xm →L[ℝ] X) (iY : Ym →L[ℝ] Lp N 2 μ)
    (hiX : ∀ x : Xm, (IX (iX x) : Ul) = lowX (IXm x : U))
    (hiY : ∀ y : Ym, (IY (iY y) : Vl) = lowY (IYm y : V))
    (Omega : ℕ → X →L[ℝ] Lp N 2 μ) (body : ℕ → X → P → N)
    (hOmega : ∀ j x, (fun p => Omega j x p) =ᵐ[μ] body j x)
    (hsum : Summable (fun j => ‖Omega j‖))
    (hLow : ∀ (x : Xm) (u : X), lowX (IXm x : U) = (IX u : Ul) →
      lowY (Hzm (IXm x : U)) = (IY (Zlin (value u)) : Vl) ∧
      ∃ f : Lp N 2 μ, lowY (HΩm (IXm x : U)) = (IY f : Vl) ∧
        (fun p => f p) =ᵐ[μ] fun p => ∑' j, body j u p) :
    iY.comp (pro002_same_higher_target_perturbation SXm TYm IXm IYm Hzm HΩm hRange) =
      (Zlin.comp value + ∑' j, Omega j).comp iX := by
  apply ContinuousLinearMap.ext
  intro x
  apply IY.injective
  apply Subtype.ext
  obtain ⟨hZ, f, hF, hfae⟩ := hLow x (iX x) (hiX x).symm
  have hseries := pro002_same_operator_sum_has_the_same_ae_body Omega body hOmega hsum (iX x)
  have hf : f = (∑' j, Omega j) (iX x) := Lp.ext (hfae.trans hseries.symm)
  change (IY (iY (pro002_same_higher_target_perturbation
    SXm TYm IXm IYm Hzm HΩm hRange x)) : Vl) = _
  rw [hiY, pro002_same_higher_target_perturbation_value]
  rw [ContinuousLinearMap.add_apply, map_add, hZ, hF, hf]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    map_add, Submodule.coe_add]

end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
