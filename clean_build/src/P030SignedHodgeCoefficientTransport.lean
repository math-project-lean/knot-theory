import P030InverseGramHodgeNegativePullback

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open scoped Matrix BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Hodge
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The same negative-Jacobian inverse-Gram equation, with both actual
coefficient transports supplied independently. No Hodge intertwining is a premise. -/
theorem inverseGramHodge_transport_neg
    (R G H : Matrix (Fin 4) (Fin 4) ℝ) (hR : R.det < 0)
    (hG : R.transpose * H * R = G) (f : V →L[ℝ] W)
    (c : Fin 6 → V) (a b : Fin 6 → W)
    (ha : actualTwoFormCoefficientPullback R a = fun k => f (c k))
    (hb : actualTwoFormCoefficientPullback R b =
      fun k => f (inverseGramHodge G c k)) :
    b = (-1 : ℝ) • inverseGramHodge H a := by
  have hs : actualTwoFormCoefficientPullback R (inverseGramHodge H a) =
      (-1 : ℝ) • (fun k => f (inverseGramHodge G c k)) := by
    rw [inverseGramHodge_pullback_neg R G H hR hG, ha, inverseGramHodge_map]
  have ht : actualTwoFormCoefficientPullback R ((-1 : ℝ) • inverseGramHodge H a) =
      fun k => f (inverseGramHodge G c k) := by
    change actualTwoFormCoefficientPullback R (fun k => (-1 : ℝ) • inverseGramHodge H a k) = _
    rw [actualTwoFormCoefficientPullback_smul]
    change (-1 : ℝ) • actualTwoFormCoefficientPullback R (inverseGramHodge H a) = _
    rw [hs]
    simp only [smul_smul, neg_mul_neg, one_mul, one_smul]
  have hUnit : IsUnit R.det := isUnit_iff_ne_zero.mpr (ne_of_lt hR)
  apply nativeTwoFormCoefficientPullback_injective R R⁻¹ (R.mul_nonsing_inv hUnit)
  exact hb.trans ht.symm

#print axioms inverseGramHodge_transport_neg
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Hodge
