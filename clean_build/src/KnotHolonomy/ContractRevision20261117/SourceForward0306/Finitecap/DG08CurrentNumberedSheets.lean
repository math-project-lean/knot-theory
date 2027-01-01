import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentSphereFilledReadback
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapSlitContraction SourceActualCapCyclicFibers
open SourceCapBranchedCarrier
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- Exactly the finite residue formula in the original sheet enumeration:
no selected origin, permutation, or reversed cyclic clock has been added. -/
def currentRadialResidueEquiv : CurrentRadialOriginFiber x d n ≃ ZMod n :=
  (capCyclicFiberEquiv x d n (sourceCapSlitInclusion x d (sourceCapSlitOrigin x d))).symm.trans
    Multiplicative.toAdd

def currentNumberedRadialSheet : Fin n ≃ CurrentRadialOriginFiber x d n :=
  (@ZMod.finEquiv n ⟨hn.ne'⟩).toEquiv.trans (currentRadialResidueEquiv x d n).symm

theorem currentNumberedRadialSheet_residue (j : Fin n) :
    currentRadialResidueEquiv x d n (currentNumberedRadialSheet x d n hn j) =
      (@ZMod.finEquiv n ⟨hn.ne'⟩) j :=
  (currentRadialResidueEquiv x d n).apply_symm_apply _

def currentPreviousSheet (j : Fin n) : Fin n :=
  ⟨j.val - 1, (Nat.sub_le _ _).trans_lt j.isLt⟩

def currentNumberedInteriorSphere (j : Fin n) (L : C(Circle,ActualInteriorMouthSource x d)) :
    C(CurrentSphereGeometry.Sphere2, ActualCapInterior x d n hn) :=
  currentInteriorRadialSphere x d n hn
    (currentNumberedRadialSheet x d n hn (currentPreviousSheet n j))
    (currentNumberedRadialSheet x d n hn j) L

open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open CurrentSphereCycle

theorem currentNumberedInteriorSphere_signed_class (j : Fin n)
    (L : C(Circle,ActualInteriorMouthSource x d)) :
    sphereMembraneClass ≫ HomologicalComplex.homologyMap
      (chainMap (currentNumberedInteriorSphere x d n hn j L)) 2 =
    currentInteriorAdjacentClass x d n hn
      (currentNumberedRadialSheet x d n hn (currentPreviousSheet n j))
      (currentNumberedRadialSheet x d n hn j) L :=
  currentInteriorSphere_class_pushforward x d n hn _ _ L

theorem currentNumberedInteriorSphere_zero_slot (L : C(Circle,ActualInteriorMouthSource x d)) :
    sphereMembraneClass ≫ HomologicalComplex.homologyMap
      (chainMap (currentNumberedInteriorSphere x d n hn ⟨0,hn⟩ L)) 2 = 0 := by
  rw [currentNumberedInteriorSphere_signed_class]
  have he : currentPreviousSheet n (⟨0,hn⟩ : Fin n) = ⟨0,hn⟩ := Fin.ext rfl
  rw [he]
  exact currentInteriorAdjacentClass_diagonal x d n hn _ L

#print axioms currentNumberedRadialSheet_residue
#print axioms currentNumberedInteriorSphere_signed_class
#print axioms currentNumberedInteriorSphere_zero_slot
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
