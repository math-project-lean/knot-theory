import KnotHolonomy.ProofExecution20261113.OriginalASDOrderRestrictionCommutesWithTheActualNativeLinearization

noncomputable section
open Set Function MeasureTheory
open scoped Topology BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

universe u v w z u₁ v₁ w₁ z₁

/-- Transport a commuting diagram on the original jet carriers through the four
fixed continuous linear equivalences. No new realization is selected. -/
theorem pro002_same_carrier_commutation_in_the_given_spaces
    {X : Type u} {Y : Type v} {Xm : Type w} {Ym : Type z}
    {SX : Type u₁} {TY : Type v₁} {SXm : Type w₁} {TYm : Type z₁}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Xm] [NormedSpace ℝ Xm]
    [NormedAddCommGroup Ym] [NormedSpace ℝ Ym]
    [NormedAddCommGroup SX] [NormedSpace ℝ SX]
    [NormedAddCommGroup TY] [NormedSpace ℝ TY]
    [NormedAddCommGroup SXm] [NormedSpace ℝ SXm]
    [NormedAddCommGroup TYm] [NormedSpace ℝ TYm]
    (IX : X ≃L[ℝ] SX) (IY : Y ≃L[ℝ] TY)
    (IXm : Xm ≃L[ℝ] SXm) (IYm : Ym ≃L[ℝ] TYm)
    (Pa : X →L[ℝ] Y) (Pam : Xm →L[ℝ] Ym)
    (RX : SXm →L[ℝ] SX) (RY : TYm →L[ℝ] TY)
    (h : RY.comp (IYm.toContinuousLinearMap.comp
          (Pam.comp IXm.symm.toContinuousLinearMap)) =
        (IY.toContinuousLinearMap.comp
          (Pa.comp IX.symm.toContinuousLinearMap)).comp RX) :
    let iX := IX.symm.toContinuousLinearMap.comp (RX.comp IXm.toContinuousLinearMap)
    let iY := IY.symm.toContinuousLinearMap.comp (RY.comp IYm.toContinuousLinearMap)
    iY.comp Pam = Pa.comp iX := by
  intro iX iY
  apply ContinuousLinearMap.ext
  intro x
  apply IY.injective
  have hx := congrArg (fun A : SXm →L[ℝ] TY => A (IXm x)) h
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply,
    iX, iY] using hx

/-- The high Hessian is the literal codomain restriction of the prescribed sum
of the two high-order maps; its coordinates are preserved exactly. -/
def pro002_same_higher_target_perturbation
    {Xm : Type u} {Ym : Type v} {U : Type w} {V : Type z}
    [NormedAddCommGroup Xm] [NormedSpace ℝ Xm]
    [NormedAddCommGroup Ym] [NormedSpace ℝ Ym]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (SXm : Submodule ℝ U) (TYm : Submodule ℝ V)
    (IXm : Xm ≃L[ℝ] SXm) (IYm : Ym ≃L[ℝ] TYm)
    (Hzm HΩm : U →L[ℝ] V)
    (h : ∀ x : Xm, (Hzm + HΩm) (IXm x : U) ∈ TYm) : Xm →L[ℝ] Ym :=
  IYm.symm.toContinuousLinearMap.comp
    (((Hzm + HΩm).comp (SXm.subtypeL.comp IXm.toContinuousLinearMap)).codRestrict TYm h)

theorem pro002_same_higher_target_perturbation_value
    {Xm : Type u} {Ym : Type v} {U : Type w} {V : Type z}
    [NormedAddCommGroup Xm] [NormedSpace ℝ Xm]
    [NormedAddCommGroup Ym] [NormedSpace ℝ Ym]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (SXm : Submodule ℝ U) (TYm : Submodule ℝ V)
    (IXm : Xm ≃L[ℝ] SXm) (IYm : Ym ≃L[ℝ] TYm)
    (Hzm HΩm : U →L[ℝ] V)
    (h : ∀ x : Xm, (Hzm + HΩm) (IXm x : U) ∈ TYm) (x : Xm) :
    (IYm (pro002_same_higher_target_perturbation SXm TYm IXm IYm Hzm HΩm h x) : V) =
      (Hzm + HΩm) (IXm x : U) := by
  simp only [pro002_same_higher_target_perturbation, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- Exact compatibility of the prescribed high Hessian gives compatibility of
the full operators, with the same low and high inclusions. -/
theorem pro002_same_higher_and_lower_sums_commute
    {X : Type u} {Y : Type v} {Xm : Type w} {Ym : Type z}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Xm] [NormedSpace ℝ Xm]
    [NormedAddCommGroup Ym] [NormedSpace ℝ Ym]
    (Pa : X →L[ℝ] Y) (Pam : Xm →L[ℝ] Ym)
    (T : X →L[ℝ] Y) (Tmh : Xm →L[ℝ] Ym)
    (iX : Xm →L[ℝ] X) (iY : Ym →L[ℝ] Y)
    (hP : iY.comp Pam = Pa.comp iX)
    (hT : iY.comp Tmh = T.comp iX) :
    iY.comp (Pam + Tmh) = (Pa + T).comp iX := by
  rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, hP, hT]

end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
