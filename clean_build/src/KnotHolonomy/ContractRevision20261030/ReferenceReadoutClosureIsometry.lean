import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-!
SOURCE_ONLY: not elaborated or kernel checked.

One elementary range-closure transport used by the actual weight proof.
An already specified ambient isometry intertwines the two readout maps;
its restriction identifies their closed ranges. This is not a Fredholm,
index, maximal-domain, or compact-perturbation theorem.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function
open scoped Topology

namespace KnotHolonomy.ContractRevision20261030.ReferenceReadoutClosureIsometry

variable {X E F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Restrict a fixed ambient isometry to the closures of the actual
readout ranges. Both inverse maps keep the same ambient values. -/
def readoutClosureIsometry (e : E ≃ₗᵢ[ℝ] F)
    (L : X →L[ℝ] E) (R : X →L[ℝ] F) (h : ∀ x, e (L x) = R x) :
    L.range.topologicalClosure ≃ₗᵢ[ℝ] R.range.topologicalClosure := by
  have hr : e '' range L = range R := by
    ext y
    constructor
    · rintro ⟨z,⟨x,rfl⟩,rfl⟩
      exact ⟨x,(h x).symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨L x,mem_range_self x,h x⟩
  have hclosure : e '' closure (range L) = closure (range R) :=
    (e.toHomeomorph.image_closure (range L)).trans (congrArg closure hr)
  have hforward (x : L.range.topologicalClosure) :
      e x.val ∈ R.range.topologicalClosure := by
    change e x.val ∈ closure (range R)
    rw [← hclosure]
    exact ⟨x.val,x.property,rfl⟩
  have hback (y : R.range.topologicalClosure) :
      e.symm y.val ∈ L.range.topologicalClosure := by
    have hy : y.val ∈ e '' closure (range L) := by
      rw [hclosure]
      exact y.property
    obtain ⟨x,hx,hxy⟩ := hy
    change e.symm y.val ∈ closure (range L)
    rw [← hxy,e.symm_apply_apply]
    exact hx
  exact
    { toFun := fun x => ⟨e x.val,hforward x⟩
      invFun := fun y => ⟨e.symm y.val,hback y⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val)
      map_add' := fun x y => Subtype.ext (map_add e x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul e c x.val)
      norm_map' := fun x => e.norm_map x.val }

theorem readoutClosureIsometry_value (e : E ≃ₗᵢ[ℝ] F)
    (L : X →L[ℝ] E) (R : X →L[ℝ] F) (h : ∀ x, e (L x) = R x)
    (x : L.range.topologicalClosure) :
    (readoutClosureIsometry e L R h x).val = e x.val := rfl

#print axioms readoutClosureIsometry
#print axioms readoutClosureIsometry_value
end KnotHolonomy.ContractRevision20261030.ReferenceReadoutClosureIsometry
end
