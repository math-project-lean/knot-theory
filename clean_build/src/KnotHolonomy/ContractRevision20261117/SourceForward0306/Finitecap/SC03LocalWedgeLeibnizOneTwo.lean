import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03OneTwoWedgeDerivative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ComplexOneWedgeSmooth
noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "A" k => (E [⋀^Fin k]→L[ℝ] ℂ)

theorem extDerivWithin_apply_one_native (a : E → A 1) (U : Set E) (x : E)
    (ha : DifferentiableWithinAt ℝ a U x) (hU : UniqueDiffWithinAt ℝ U x)
    (v : Fin 2 → E) :
    extDerivWithin a U x v = coeffDerivative 1 a U x (v 0) ![v 1] -
      coeffDerivative 1 a U x (v 1) ![v 0] := by
  have he0 : (0 : Fin 2).removeNth v = ![v 1] := by
    funext j
    fin_cases j <;> rfl
  have he1 : (1 : Fin 2).removeNth v = ![v 0] := by
    funext j
    fin_cases j <;> rfl
  rw [extDerivWithin_apply ha hU,Fin.sum_univ_two,he0,he1]
  simp [coeffDerivative,sub_eq_add_neg]

theorem extDerivWithin_apply_two_native (a : E → A 2) (U : Set E) (x : E)
    (ha : DifferentiableWithinAt ℝ a U x) (hU : UniqueDiffWithinAt ℝ U x)
    (v : Fin 3 → E) :
    extDerivWithin a U x v = coeffDerivative 2 a U x (v 0) ![v 1,v 2] -
      coeffDerivative 2 a U x (v 1) ![v 0,v 2] +
      coeffDerivative 2 a U x (v 2) ![v 0,v 1] := by
  have he0 : (0 : Fin 3).removeNth v = ![v 1,v 2] := by
    funext j
    fin_cases j <;> rfl
  have he1 : (1 : Fin 3).removeNth v = ![v 0,v 2] := by
    funext j
    fin_cases j <;> rfl
  have he2 : (2 : Fin 3).removeNth v = ![v 0,v 1] := by
    funext j
    fin_cases j <;> rfl
  rw [extDerivWithin_apply ha hU,Fin.sum_univ_three,he0,he1,he2]
  simp [coeffDerivative,sub_eq_add_neg]

theorem extDerivWithin_apply_three_native (a : E → A 3) (U : Set E) (x : E)
    (ha : DifferentiableWithinAt ℝ a U x) (hU : UniqueDiffWithinAt ℝ U x)
    (v : Fin 4 → E) :
    extDerivWithin a U x v = coeffDerivative 3 a U x (v 0) ![v 1,v 2,v 3] -
      coeffDerivative 3 a U x (v 1) ![v 0,v 2,v 3] +
      coeffDerivative 3 a U x (v 2) ![v 0,v 1,v 3] -
      coeffDerivative 3 a U x (v 3) ![v 0,v 1,v 2] := by
  have he0 : (0 : Fin 4).removeNth v = ![v 1,v 2,v 3] := by
    funext j
    fin_cases j <;> rfl
  have he1 : (1 : Fin 4).removeNth v = ![v 0,v 2,v 3] := by
    funext j
    fin_cases j <;> rfl
  have he2 : (2 : Fin 4).removeNth v = ![v 0,v 1,v 3] := by
    funext j
    fin_cases j <;> rfl
  have he3 : (3 : Fin 4).removeNth v = ![v 0,v 1,v 2] := by
    funext j
    fin_cases j <;> rfl
  rw [extDerivWithin_apply ha hU,Fin.sum_univ_four,he0,he1,he2,he3]
  simp [coeffDerivative,sub_eq_add_neg]

theorem vecHeadTailPair (u v : E) : Matrix.vecHead (Matrix.vecTail ![u,v]) = v := rfl
theorem vecHeadTailConsOne (u v : E) :
    Matrix.vecHead (Matrix.vecTail (Matrix.vecCons u (fun _ : Fin 1 => v))) = v := rfl
theorem singletonVec_eq_const (u : E) : (![u] : Fin 1 → E) = (fun _ => u) := by
  funext i
  fin_cases i
  rfl

/-- The exact first nontrivial degree-4 Leibniz identity (1,2), on
unscaled native real tangent CAMs with complex coefficients. -/
theorem localWedgeLeibniz₁₂ (a : E → A 1) (b : E → A 2) (U : Set E) (x : E)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hx : x ∈ U) (hU : UniqueDiffWithinAt ℝ U x) :
    extDerivWithin (fun y => complexWedge₁ 2 (a y) (b y)) U x =
      complexWedge₂₂ (extDerivWithin a U x) (b x) -
      complexWedge₁ 3 (a x) (extDerivWithin b U x) := by
  have hA := ha.differentiableOn (by simp) x hx
  have hB := hb.differentiableOn (by simp) x hx
  have hW := (complexWedge₁_smooth ha hb).differentiableOn (by simp) x hx
  ext v
  rw [ContinuousAlternatingMap.sub_apply,
    extDerivWithin_apply_three_native _ U x hW hU]
  simp only [complexWedge₁₂_coefficientDerivative _ _ U x _ _ hA hB hU,
    complexWedge₂₂_apply,complexWedge₁₃_apply,
    extDerivWithin_apply_one_native _ U x hA hU,
    extDerivWithin_apply_two_native _ U x hB hU,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,vecHeadTailPair,singletonVec_eq_const,vecHeadTailConsOne]
  ring

#print axioms localWedgeLeibniz₁₂
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
