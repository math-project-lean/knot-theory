import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07SignedCollarBlockCoefficients
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
open GC03
def coordinateSplit (m : ℕ) : Coord (m+1) ≃L[ℝ] Coord m × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (tailCoords x,x 0)
      invFun := fun x => Fin.cons x.2 x.1
      left_inv := fun x => by ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp [tailCoords]
      right_inv := fun x => by ext <;> simp [tailCoords]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
theorem split_apply {m : ℕ} (x : Coord (m+1)) : coordinateSplit m x = (tailCoords x,x 0) := rfl
#print axioms coordinateSplit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
