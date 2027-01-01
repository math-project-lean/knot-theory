import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ComplexOneWedge
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "A" k => (E [⋀^Fin k]→L[ℝ] ℂ)

theorem complexWedge₁₂_apply (a : A 1) (b : A 2) (v : Fin 3 → E) :
    complexWedge₁ 2 a b v = a (fun _ => v 0) * b ![v 1,v 2] -
      a (fun _ => v 1) * b ![v 0,v 2] + a (fun _ => v 2) * b ![v 0,v 1] := by
  have h₀ : (0 : Fin 3).removeNth v = ![v 1,v 2] := by
    funext j
    fin_cases j <;> rfl
  have h₁ : (1 : Fin 3).removeNth v = ![v 0,v 2] := by
    funext j
    fin_cases j <;> rfl
  have h₂ : (2 : Fin 3).removeNth v = ![v 0,v 1] := by
    funext j
    fin_cases j <;> rfl
  rw [complexWedge₁_apply,Fin.sum_univ_three,h₀,h₁,h₂]
  simp [sub_eq_add_neg]

theorem complexWedge₁₃_apply (a : A 1) (b : A 3) (v : Fin 4 → E) :
    complexWedge₁ 3 a b v = a (fun _ => v 0) * b ![v 1,v 2,v 3] -
      a (fun _ => v 1) * b ![v 0,v 2,v 3] + a (fun _ => v 2) * b ![v 0,v 1,v 3] -
      a (fun _ => v 3) * b ![v 0,v 1,v 2] := by
  have h₀ : (0 : Fin 4).removeNth v = ![v 1,v 2,v 3] := by
    funext j
    fin_cases j <;> rfl
  have h₁ : (1 : Fin 4).removeNth v = ![v 0,v 2,v 3] := by
    funext j
    fin_cases j <;> rfl
  have h₂ : (2 : Fin 4).removeNth v = ![v 0,v 1,v 3] := by
    funext j
    fin_cases j <;> rfl
  have h₃ : (3 : Fin 4).removeNth v = ![v 0,v 1,v 2] := by
    funext j
    fin_cases j <;> rfl
  rw [complexWedge₁_apply,Fin.sum_univ_four,h₀,h₁,h₂,h₃]
  simp [sub_eq_add_neg]

#print axioms complexWedge₁₂_apply
#print axioms complexWedge₁₃_apply
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
