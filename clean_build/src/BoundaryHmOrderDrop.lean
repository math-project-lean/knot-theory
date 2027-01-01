import GeometryLocalizedCompletion
import KnotHolonomy.ContractRevision20261125.P003.P033OriginalBoundaryNegativeDual

/-! The consecutive-order map is built on the literal original boundary
Hm spaces and original dense insertion. Its local version is the restriction
of that same map to the actual compact-stage closures. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 200000
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Function Filter MeasureTheory
open scoped Topology BigOperators InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261125.P003
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open BoundaryActualSobolev P033OriginalBoundaryNegativeDual NativeSobolevCompletion
open P038.LocalizedCompletion
namespace P038.BoundaryOrderDrop
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) (side : Bool) (circle0 : Circle)

local instance boundaryCoreAddCommGroup : AddCommGroup (BoundaryActualCore.Core S hS side) :=
  (BoundaryActualCore.Core S hS side).addCommGroup
local instance boundaryCoreModule : Module ℝ (BoundaryActualCore.Core S hS side) :=
  (BoundaryActualCore.Core S hS side).module

theorem originalInsertion_order_norm (m : ℕ) (s : BoundaryActualCore.Core S hS side) :
    ‖hmInsertion S hS side circle0 m s‖ ≤ ‖hmInsertion S hS side circle0 (m+1) s‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [hmInsertion,coreInsertion_norm_sq]
  change (∑ j : Fin (m+1), (⟪scalarLpMap S hS side circle0 j.val s,scalarLpMap S hS side circle0 j.val s⟫_ℝ +
    ⟪covectorLpMap S hS side circle0 j.val s,covectorLpMap S hS side circle0 j.val s⟫_ℝ)) ≤
    ∑ j : Fin ((m+1)+1), (⟪scalarLpMap S hS side circle0 j.val s,scalarLpMap S hS side circle0 j.val s⟫_ℝ +
      ⟪covectorLpMap S hS side circle0 j.val s,covectorLpMap S hS side circle0 j.val s⟫_ℝ)
  conv_rhs => rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc]
  exact le_add_of_nonneg_right (add_nonneg real_inner_self_nonneg real_inner_self_nonneg)

def originalOrderDrop (m : ℕ) : Hm S hS side circle0 (m+1) →L[ℝ] Hm S hS side circle0 m :=
  (hmInsertion S hS side circle0 m).extendOfNorm (hmInsertion S hS side circle0 (m+1))

theorem originalOrderDrop_core (m : ℕ) (s : BoundaryActualCore.Core S hS side) :
    originalOrderDrop S hS side circle0 m (hmInsertion S hS side circle0 (m+1) s) =
      hmInsertion S hS side circle0 m s := by
  exact LinearMap.extendOfNorm_eq (hmInsertion_denseRange S hS side circle0 (m+1))
    ⟨1,fun s => by simpa only [one_mul] using originalInsertion_order_norm S hS side circle0 m s⟩ s

theorem originalOrderDrop_norm (m : ℕ) (u : Hm S hS side circle0 (m+1)) :
    ‖originalOrderDrop S hS side circle0 m u‖ ≤ ‖u‖ := by
  simpa only [originalOrderDrop,one_mul] using LinearMap.norm_extendOfNorm_apply_le (f := hmInsertion S hS side circle0 m)
    (hmInsertion_denseRange S hS side circle0 (m+1)) 1
    (fun s => by simpa only [one_mul] using originalInsertion_order_norm S hS side circle0 m s) u

#print axioms originalOrderDrop_core
#print axioms originalOrderDrop_norm
end P038.BoundaryOrderDrop
