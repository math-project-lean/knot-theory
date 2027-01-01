import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentSpherePositiveGenerator
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentOrderedSphereReadback
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function CategoryTheory AlgebraicTopology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceCapBranchedCarrier
open CurrentSphereGeometry

def currentPositiveSphereGenerator : (chainComplexQ Sphere2).homology 2 :=
  currentSpherePositiveRationalIso.hom.hom (ULift.up (1:ℚ))

theorem currentOrderedSphere_push_positive_generator
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (j : Fin n) (i : Fin 2) :
    (HomologicalComplex.homologyMap (chainMap (currentOrderedInteriorSphere x d n hn j i))
        2).hom currentPositiveSphereGenerator =
      (currentInteriorAdjacentClass x d n hn
        (currentNumberedRadialSheet x d n hn (currentPreviousSheet n j))
        (currentNumberedRadialSheet x d n hn j) (originalInteriorCircle x d i)).hom
          (ULift.up (1:ℚ)) := by
  exact congrArg (fun k => k.hom (ULift.up (1:ℚ)))
    (currentOrderedInteriorSphere_signed_class x d n hn j i)

theorem currentOrderedSphere_push_positive_generator_zero
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) (i : Fin 2) :
    (HomologicalComplex.homologyMap
      (chainMap (currentOrderedInteriorSphere x d n hn ⟨0,hn⟩ i)) 2).hom
      currentPositiveSphereGenerator = 0 := by
  exact congrArg (fun k => k.hom (ULift.up (1:ℚ)))
    (currentOrderedInteriorSphere_zero_slot x d n hn i)

#print axioms currentOrderedSphere_push_positive_generator
#print axioms currentOrderedSphere_push_positive_generator_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
