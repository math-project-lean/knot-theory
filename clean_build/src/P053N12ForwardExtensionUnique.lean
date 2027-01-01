import Mathlib.Analysis.Normed.Operator.Extend

/-! An existing continuous material map with the literal dense-core values
is the canonical norm extension of those values.  Its operator norm proves
the needed bound; no separate boundedness assumption is introduced. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 160000
open Function
open scoped Topology
namespace P053.N12ForwardExtensionUnique
universe u v w
variable {EC : Type u} [AddCommGroup EC] [Module ℝ EC]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem core_bound (f : EC →ₗ[ℝ] F) (im : EC →ₗ[ℝ] E)
    (g : E →L[ℝ] F) (h : ∀ a, g (im a) = f a) :
    ∃ B : ℝ, ∀ a, ‖f a‖ ≤ B * ‖im a‖ := by
  refine ⟨‖g‖, fun a => ?_⟩
  rw [← h a]
  exact g.le_opNorm (im a)

theorem extension_core (f : EC →ₗ[ℝ] F) (im : EC →ₗ[ℝ] E)
    (hdense : DenseRange im) (g : E →L[ℝ] F)
    (h : ∀ a, g (im a) = f a) (a : EC) :
    f.extendOfNorm im (im a) = f a :=
  LinearMap.extendOfNorm_eq hdense (core_bound f im g h) a

theorem extension_eq (f : EC →ₗ[ℝ] F) (im : EC →ₗ[ℝ] E)
    (hdense : DenseRange im) (g : E →L[ℝ] F)
    (h : ∀ a, g (im a) = f a) : f.extendOfNorm im = g := by
  have he : (fun x => f.extendOfNorm im x) = (fun x => g x) :=
    hdense.equalizer (f.extendOfNorm im).continuous g.continuous
      (funext fun a => (extension_core f im hdense g h a).trans (h a).symm)
  apply ContinuousLinearMap.ext
  intro x
  exact congrFun he x

#print axioms core_bound
#print axioms extension_core
#print axioms extension_eq
end P053.N12ForwardExtensionUnique
