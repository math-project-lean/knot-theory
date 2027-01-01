import P053ParallelMetricField
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The orthogonal root projector of a smooth unit parallel Cartan field.
The covariant commutation formula includes the derivative of that field. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 500000
open Set Function
open scoped Topology InnerProductSpace ContDiff
namespace P053.ParallelRootProjection
universe u v
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def value (h : V) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V - (innerSL ℝ h).smulRight h

theorem value_apply (h a : V) : value h a = a - inner ℝ h a • h := rfl

theorem annihilates (h : V) (hh : ‖h‖ = 1) (a : V) :
    inner ℝ h (value h a) = 0 := by
  simp [value_apply,inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,hh]

theorem fixes (h a : V) (ha : inner ℝ h a = 0) : value h a = a := by
  simp only [value_apply,ha,zero_smul,sub_zero]

theorem idempotent (h : V) (hh : ‖h‖ = 1) (a : V) :
    value h (value h a) = value h a := fixes h _ (annihilates h hh a)

theorem selfAdjoint (h a b : V) :
    inner ℝ (value h a) b = inner ℝ a (value h b) := by
  simp [value_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,
    inner_smul_right,real_inner_comm,mul_comm]

theorem norm_le (h : V) (hh : ‖h‖ = 1) (a : V) : ‖value h a‖ ≤ ‖a‖ := by
  have he : ‖value h a‖^2 = inner ℝ a (value h a) := by
    rw [← real_inner_self_eq_norm_sq]
    exact (selfAdjoint h a (value h a)).trans (congrArg (inner ℝ a) (idempotent h hh a))
  have hb := real_inner_le_norm a (value h a)
  by_cases hz : ‖value h a‖ = 0
  · simpa only [hz] using norm_nonneg a
  · have hp : 0 < ‖value h a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    nlinarith

theorem natural (e : V ≃ₗᵢ[ℝ] V) (h a : V) :
    value (e h) (e a) = e (value h a) := by
  simp only [value_apply,e.inner_map_map,map_sub,map_smul]

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth {U : Set E} {H : E → V} (hH : ContDiffOn ℝ ∞ H U) :
    ContDiffOn ℝ ∞ (fun x => value (H x)) U :=
  contDiffOn_const.sub (((innerSL ℝ).contDiff.comp_contDiffOn hH).smulRight hH)

theorem covariant_apply (Γ : E → E →L[ℝ] V →L[ℝ] V)
    (H f : E → V) (x : E)
    (hH : DifferentiableAt ℝ H x) (hf : DifferentiableAt ℝ f x)
    (hskew : ∀ v a b, inner ℝ (Γ x v a) b + inner ℝ a (Γ x v b) = 0)
    (hparallel : ∀ v, fderiv ℝ H x v + Γ x v (H x) = 0) (v : E) :
    fderiv ℝ (fun y => value (H y) (f y)) x v +
      Γ x v (value (H x) (f x)) =
        value (H x) (fderiv ℝ f x v + Γ x v (f x)) := by
  have hp := eq_neg_of_add_eq_zero_left (hparallel v)
  have hc : fderiv ℝ (fun y => inner ℝ (H y) (f y)) x v =
      inner ℝ (H x) (fderiv ℝ f x v + Γ x v (f x)) := by
    rw [fderiv_inner_apply ℝ hH hf,hp,inner_neg_left,inner_add_right]
    have hs := hskew v (H x) (f x)
    linarith
  change fderiv ℝ (fun y => f y - inner ℝ (H y) (f y) • H y) x v +
    Γ x v (f x - inner ℝ (H x) (f x) • H x) = _
  have hsm : DifferentiableAt ℝ (fun y => inner ℝ (H y) (f y) • H y) x :=
    (hH.inner ℝ hf).smul hH
  rw [fderiv_fun_sub hf hsm,
    fderiv_fun_smul (hH.inner ℝ hf) hH]
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,
    hp,hc,map_sub,map_smul,value_apply,smul_neg]
  abel

#print axioms idempotent
#print axioms selfAdjoint
#print axioms norm_le
#print axioms natural
#print axioms smooth
#print axioms covariant_apply
end P053.ParallelRootProjection
