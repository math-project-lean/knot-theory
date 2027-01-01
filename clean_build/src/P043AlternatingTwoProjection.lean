import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Tactic

/-! The bounded genuine alternating projection in two tangent slots.
It is the identity on genuine two-forms and commutes with simultaneous
slot pullback and colour-linear maps. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option maxHeartbeats 160000
set_option maxRecDepth 8192
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043AlternatingTwoProjection
open ContinuousMultilinearMap
variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def project (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) V) :
    E [⋀^Fin 2]→L[ℝ] V where
  toContinuousMultilinearMap := (1/2 : ℝ) • (T - ContinuousMultilinearMap.domDomCongr (Equiv.swap 0 1) T)
  map_eq_zero_of_eq' := by
    intro v i j hij hne
    have h01 : v 0 = v 1 := by
      fin_cases i <;> fin_cases j
      · exact False.elim (hne rfl)
      · exact hij
      · exact hij.symm
      · exact False.elim (hne rfl)
    have hv : (v ∘ Equiv.swap (0 : Fin 2) 1) = v := by
      funext k
      fin_cases k <;> simp [Function.comp_def, h01]
    change (1/2 : ℝ) • (T v - T (v ∘ Equiv.swap 0 1)) = 0
    rw [hv, sub_self, smul_zero]

theorem project_apply (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) V)
    (v : Fin 2 → E) :
    project T v = (1/2 : ℝ) • (T v - T (v ∘ Equiv.swap 0 1)) := rfl

def linear : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) V →ₗ[ℝ]
    E [⋀^Fin 2]→L[ℝ] V where
  toFun := project
  map_add' T U := by
    ext v
    change (1/2 : ℝ) • ((T v + U v) - (T (v ∘ Equiv.swap 0 1) + U (v ∘ Equiv.swap 0 1))) =
      (1/2 : ℝ) • (T v - T (v ∘ Equiv.swap 0 1)) +
      (1/2 : ℝ) • (U v - U (v ∘ Equiv.swap 0 1))
    rw [add_sub_add_comm, smul_add]
  map_smul' c T := by
    ext v
    change (1/2 : ℝ) • (c • T v - c • T (v ∘ Equiv.swap 0 1)) =
      c • ((1/2 : ℝ) • (T v - T (v ∘ Equiv.swap 0 1)))
    rw [←smul_sub, smul_comm]

theorem project_norm_le (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) V) :
    ‖project T‖ ≤ ‖T‖ := by
  change ‖(1/2 : ℝ) • (T - ContinuousMultilinearMap.domDomCongr (Equiv.swap 0 1) T)‖ ≤ ‖T‖
  rw [norm_smul]
  have h := norm_sub_le T (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1) T)
  rw [ContinuousMultilinearMap.norm_domDomCongr] at h
  norm_num only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ)<1/2)]
  linarith

def continuousLinear : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) V →L[ℝ]
    E [⋀^Fin 2]→L[ℝ] V :=
  (linear (E:=E) (V:=V)).mkContinuous 1 (fun T => by
    change ‖project T‖ ≤ 1 * ‖T‖
    simpa using project_norm_le T)

theorem continuousLinear_apply (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) V) :
    continuousLinear T = project T := rfl

theorem project_alternating (T : E [⋀^Fin 2]→L[ℝ] V) :
    project T.toContinuousMultilinearMap = T := by
  ext v
  rw [project_apply]
  have h := T.toAlternatingMap.map_swap v (i:=0) (j:=1) (by decide)
  change T (v ∘ Equiv.swap 0 1) = - T v at h
  change (1/2 : ℝ) • (T v - T (v ∘ Equiv.swap 0 1)) = T v
  rw [h, sub_neg_eq_add, ←two_smul ℝ, smul_smul]
  norm_num

theorem natural (T U : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) V)
    (L : E→L[ℝ]E) (Q : V→L[ℝ]V)
    (h : ∀ v, U (fun j => L (v j)) = Q (T v)) (v : Fin 2 → E) :
    project U (fun j => L (v j)) = Q (project T v) := by
  rw [project_apply, project_apply]
  have hs : ((fun j => L (v j)) ∘ Equiv.swap (0 : Fin 2) 1) =
      (fun j => L ((v ∘ Equiv.swap (0 : Fin 2) 1) j)) := rfl
  rw [hs, h, h, map_smul, map_sub]

#print axioms project_alternating
#print axioms natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043AlternatingTwoProjection
end
