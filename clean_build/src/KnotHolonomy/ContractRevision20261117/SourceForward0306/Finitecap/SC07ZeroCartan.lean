import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07NativeRawPrism
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
open ContinuousAlternatingMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The lowest-degree endpoint formula has the time contraction of d only:
an alternating zero-form has no negative-degree contraction. -/
theorem contractTime_zero_alt (D : (E × ℝ) →L[ℝ] TimeForms (X := E) 0) :
    contractTime 0 (alternatizeUncurryFin D) = restrictTime 0 (D (0,1)) := by
  ext v
  let w : Fin 1 → E × ℝ := Fin.cons (0,1) ((ContinuousLinearMap.inl ℝ E ℝ) ∘ v)
  change (alternatizeUncurryFin D) w = D (0,1) ((ContinuousLinearMap.inl ℝ E ℝ) ∘ v)
  rw [alternatizeUncurryFin_apply,Fin.sum_univ_one]
  have hw : w 0 = (0,1) := rfl
  have he : (0 : Fin 1).removeNth w = (ContinuousLinearMap.inl ℝ E ℝ) ∘ v := by
    funext j
    exact Fin.elim0 j
  rw [hw,he]
  simp

#print axioms contractTime_zero_alt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
