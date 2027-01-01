import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentFamilyJoinedCylinder
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology Metric
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBranchedCarrier
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (e : CurrentRadialOriginFiber x d n)
variable (L : C(I × Circle,ActualInteriorMouthSource x d))
def currentMouthCircleSlice (s : I) : C(Circle,ActualInteriorMouthSource x d) :=
  L.comp ⟨fun z => (s,z), continuous_const.prodMk continuous_id⟩

theorem currentFamilyJoinedCylinder_slice (f : CurrentRadialOriginFiber x d n) (s t : I) (z : Circle) :
    currentFamilyInteriorJoinedCylinder x d n hn e L f (t,(s,z)) =
      currentInteriorJoinedCylinder x d n hn e (currentMouthCircleSlice x d L s) f (t,z) := by
  change ((currentFamilyInteriorRadialPath x d n hn f L).trans
    (currentFamilyInteriorRadialPath x d n hn e L).symm) t (s,z) =
      ((currentInteriorRadialPath x d n hn f (currentMouthCircleSlice x d L s)).trans
        (currentInteriorRadialPath x d n hn e (currentMouthCircleSlice x d L s)).symm) t z
  simp only [Path.trans_apply]
  split_ifs <;> rfl
#print axioms currentFamilyJoinedCylinder_slice
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
