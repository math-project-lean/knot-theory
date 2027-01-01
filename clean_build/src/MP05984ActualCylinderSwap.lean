import MP05983ActualPoleSwap
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05984
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapAngularNormalBox
open SourceActualCapSlitSheets SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapClockwiseDeck
open MP05982 MP05983 DG08.CurrentSphereGeometry
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (L : C(Circle,CapInteriorCore x d)) (n : ℕ) (hn : 0<n)
variable (e f : CapSlitCoverFiber x d n)
theorem directRadialPath_reverse (t : I) (z : Circle) :
    directRadialPath x d L n hn e f (reverseTime t) z =
      directRadialPath x d L n hn f e t z := by
  change (directRadialPath x d L n hn e f).symm t z = _
  simp only [directRadialPath,Path.trans_symm,Path.symm_symm]
theorem swappedCurrentSphere_poleSwap :
    (swappedCurrentSphere x d L n hn e f).comp poleSwap =
      swappedCurrentSphere x d L n hn f e := by
  apply ContinuousMap.ext
  intro q
  obtain ⟨⟨t,z⟩,rfl⟩ := suspensionToSphere_surjective q
  change swappedCurrentSphere x d L n hn e f (poleSwap (suspensionToSphere (t,z))) = _
  rw [poleSwap_suspension,swappedCurrentSphere_suspension,swappedCurrentSphere_suspension,
    directRadialPath_reverse]
#print axioms directRadialPath_reverse
#print axioms swappedCurrentSphere_poleSwap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05984
