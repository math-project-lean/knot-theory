import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentInteriorCylinder
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentSphereGeometry
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology Metric
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier
open CurrentSphereGeometry
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (e f : CurrentRadialOriginFiber x d n)
variable (L : C(Circle,ActualInteriorMouthSource x d))

theorem currentInteriorJoinedCylinder_factors :
    Function.FactorsThrough (currentInteriorJoinedCylinder x d n hn e L f) suspensionToSphere := by
  intro q q' heq
  rcases eq_or_of_suspensionToSphere_eq heq with he | ⟨h,h'⟩ | ⟨h,h'⟩
  · exact congrArg (currentInteriorJoinedCylinder x d n hn e L f) he
  · rcases q with ⟨a,z⟩; rcases q' with ⟨a',z'⟩
    dsimp at h h'
    subst a; subst a'
    rw [currentInteriorJoinedCylinder_zero,currentInteriorJoinedCylinder_zero]
  · rcases q with ⟨a,z⟩; rcases q' with ⟨a',z'⟩
    dsimp at h h'
    subst a; subst a'
    rw [currentInteriorJoinedCylinder_one,currentInteriorJoinedCylinder_one]

theorem currentSphereSuspension_isQuotientMap : IsQuotientMap suspensionToSphere := by
  have hc : IsClosedMap suspensionToSphere := by
    intro s hs
    exact (hs.isCompact.image suspensionToSphere.continuous).isClosed
  exact hc.isQuotientMap suspensionToSphere.continuous suspensionToSphere_surjective

/-- Actual current radial sphere with north sheet f, south sheet e, and
the literal common equator. The range stays in the same native interior. -/
def currentInteriorRadialSphere : C(Sphere2,ActualCapInterior x d n hn) :=
  currentSphereSuspension_isQuotientMap.lift (currentInteriorJoinedCylinder x d n hn e L f)
    (currentInteriorJoinedCylinder_factors x d n hn e f L)

theorem currentInteriorRadialSphere_suspension (a : I) (z : Circle) :
    currentInteriorRadialSphere x d n hn e f L (suspensionToSphere (a,z)) =
      currentInteriorJoinedCylinder x d n hn e L f (a,z) := by
  exact DFunLike.congr_fun (currentSphereSuspension_isQuotientMap.lift_comp
    (currentInteriorJoinedCylinder x d n hn e L f)
    (currentInteriorJoinedCylinder_factors x d n hn e f L)) (a,z)

theorem currentInteriorRadialSphere_north :
    currentInteriorRadialSphere x d n hn e f L Sphere2.north =
      currentInteriorPole x d n hn f L := by
  rw [← (suspensionToSphere_eq_north_iff (0,1)).mpr rfl,
    currentInteriorRadialSphere_suspension,currentInteriorJoinedCylinder_zero]

theorem currentInteriorRadialSphere_south :
    currentInteriorRadialSphere x d n hn e f L Sphere2.south =
      currentInteriorPole x d n hn e L := by
  rw [← (suspensionToSphere_eq_south_iff (1,1)).mpr rfl,
    currentInteriorRadialSphere_suspension,currentInteriorJoinedCylinder_one]

theorem currentInteriorRadialSphere_compact :
    IsCompact (range (currentInteriorRadialSphere x d n hn e f L)) :=
  isCompact_range (currentInteriorRadialSphere x d n hn e f L).continuous

#print axioms currentInteriorRadialSphere_suspension
#print axioms currentInteriorRadialSphere_compact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
