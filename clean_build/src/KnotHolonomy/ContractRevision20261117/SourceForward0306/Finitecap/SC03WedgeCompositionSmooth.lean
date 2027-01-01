import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ComplexWedgeContinuous
noncomputable section
set_option autoImplicit false
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ] ℂ)
local notation "A₄" => (E [⋀^Fin 4]→L[ℝ] ℂ)

theorem complexWedge₂₂_smooth {s : Set X} {a b : X → A₂}
    (ha : ContDiffOn ℝ ∞ a s) (hb : ContDiffOn ℝ ∞ b s) :
    ContDiffOn ℝ ∞ (fun z => complexWedge₂₂ (a z) (b z)) s := by
  let L : A₂ →L[ℝ] A₂ →L[ℝ] A₄ := complexWedge₂₂CLM (E := E)
  have hL : ContDiff ℝ ∞ (⇑L : A₂ → (A₂ →L[ℝ] A₄)) :=
    @ContinuousLinearMap.contDiff ℝ A₂ (A₂ →L[ℝ] A₄) _ _ _ _ _ ∞ L
  have h := (hL.comp_contDiffOn ha).clm_apply hb
  exact h
#print axioms complexWedge₂₂_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
