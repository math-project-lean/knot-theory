import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Path

/-!
The actual continuous circle map of an original closed interval path.
The positive parametrization is exp(2πit), and its pullback is exactly the
given path, including both endpoints. No homology or orientation claim
is assumed here.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentLoopCircle

variable {X : Type*} [TopologicalSpace X] {p : X}

def positiveCircleParam : C(unitInterval, Circle) :=
  Circle.exp.comp ⟨fun t => 2 * Real.pi * (t : ℝ), by fun_prop⟩

theorem positiveCircleParam_zero : positiveCircleParam 0 = 1 := by
  simp [positiveCircleParam]

theorem positiveCircleParam_one : positiveCircleParam 1 = 1 := by
  simp [positiveCircleParam]

def loopAddCircle (γ : Path p p) : C(AddCircle (1 : ℝ), X) :=
  ⟨AddCircle.liftIco 1 0 γ.extend,
    AddCircle.liftIco_zero_continuous
      (by rw [γ.extend_zero, γ.extend_one]) γ.extend.continuous.continuousOn⟩

theorem loopAddCircle_param (γ : Path p p) (t : unitInterval) :
    loopAddCircle γ ((t : ℝ) : AddCircle (1 : ℝ)) = γ t := by
  by_cases ht : (t : ℝ) < 1
  · change AddCircle.liftIco 1 0 γ.extend ((t : ℝ) : AddCircle (1 : ℝ)) = γ t
    rw [AddCircle.liftIco_zero_coe_apply ⟨t.2.1, ht⟩, γ.extend_extends']
  · have ht1 : t = 1 := Subtype.ext (le_antisymm t.2.2 (le_of_not_gt ht))
    subst t
    have he : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
      simp
    change loopAddCircle γ ((1 : ℝ) : AddCircle (1 : ℝ)) = γ 1
    rw [he]
    change AddCircle.liftIco 1 0 γ.extend ((0 : ℝ) : AddCircle (1 : ℝ)) = γ 1
    rw [AddCircle.liftIco_zero_coe_apply (by norm_num : (0 : ℝ) ∈ Ico 0 1)]
    simp

def loopCircle (γ : Path p p) : C(Circle, X) :=
  (loopAddCircle γ).comp
    ⟨(AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm,
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm.continuous⟩

theorem positiveCircleParam_eq_homeomorph (t : unitInterval) :
    positiveCircleParam t =
      AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
        ((t : ℝ) : AddCircle (1 : ℝ)) := by
  simp [positiveCircleParam, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]

theorem loopCircle_param (γ : Path p p) (t : unitInterval) :
    loopCircle γ (positiveCircleParam t) = γ t := by
  rw [positiveCircleParam_eq_homeomorph]
  change loopAddCircle γ
    ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
        ((t : ℝ) : AddCircle (1 : ℝ)))) = γ t
  rw [Homeomorph.symm_apply_apply, loopAddCircle_param]

theorem positiveCircleParam_surjective : Surjective positiveCircleParam := by
  intro z
  obtain ⟨a, ha⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective z
  have ha' : a ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Icc (0 : ℝ) (0 + 1) := by
    rw [AddCircle.coe_image_Icc_eq]
    trivial
  obtain ⟨t, ht, hta⟩ := ha'
  let u : unitInterval := ⟨t, by simpa using ht⟩
  refine ⟨u, ?_⟩
  rw [positiveCircleParam_eq_homeomorph]
  exact (congrArg (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero) hta).trans ha

theorem loopCircle_one (γ : Path p p) : loopCircle γ 1 = p := by
  rw [← positiveCircleParam_zero, loopCircle_param, γ.source]

#print axioms loopCircle_param
#print axioms positiveCircleParam_surjective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentLoopCircle
