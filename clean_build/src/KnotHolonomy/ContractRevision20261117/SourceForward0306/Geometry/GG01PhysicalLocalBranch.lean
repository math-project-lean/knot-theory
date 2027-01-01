import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01PhysicalTimeLift
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapCyclicCover SourceActualSeifertCap SourceActualCapPositiveMeridian
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open GG20 GG22
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (G : Completion.Geometry d.disk) (n : ℕ)

def actualBoundaryLiftAt (b : KnotHolonomy.Family.KnotComplement.Complement d.representative) :
    ActualBoundaryCover x d n :=
  ⟨(Classical.choose (capCyclicCoverProjection_surjective x d n
      (sourceCapBoundaryInclusion x d b)),b),
    Classical.choose_spec (capCyclicCoverProjection_surjective x d n
      (sourceCapBoundaryInclusion x d b))⟩

theorem actualBoundaryLiftAt_projection (b : KnotHolonomy.Family.KnotComplement.Complement d.representative) :
    actualBoundaryCoverProjection x d n (actualBoundaryLiftAt x d n b)=b := rfl

theorem actualBoundary_localHomeomorph :
    IsLocalHomeomorph (actualBoundaryCoverProjection x d n) :=
  (capCyclicCoverProjection_isCovering x d n).isLocalHomeomorph.pullback_snd
    (sourceCapBoundaryInclusion x d).continuous

def actualBoundaryBranchChart (b : KnotHolonomy.Family.KnotComplement.Complement d.representative) :
    OpenPartialHomeomorph (ActualBoundaryCover x d n)
      (KnotHolonomy.Family.KnotComplement.Complement d.representative) :=
  Classical.choose (actualBoundary_localHomeomorph x d n (actualBoundaryLiftAt x d n b))

theorem actualBoundaryBranchChart_spec (b : KnotHolonomy.Family.KnotComplement.Complement d.representative) :
    actualBoundaryLiftAt x d n b∈(actualBoundaryBranchChart x d n b).source ∧
    (actualBoundaryCoverProjection x d n : ActualBoundaryCover x d n → _) =
      (actualBoundaryBranchChart x d n b : ActualBoundaryCover x d n → _) :=
  Classical.choose_spec (actualBoundary_localHomeomorph x d n (actualBoundaryLiftAt x d n b))

def actualPhysicalBranchDomain (q0 : physicalEndOpen G true) : Set (physicalEndOpen G true) :=
  (actualPhysicalEndProjection G true) ⁻¹'
    (actualBoundaryBranchChart x d n (actualPhysicalEndProjection G true q0)).target

def actualPhysicalBoundaryBranch (q0 q : physicalEndOpen G true) : ActualBoundaryCover x d n :=
  (actualBoundaryBranchChart x d n (actualPhysicalEndProjection G true q0)).symm
    (actualPhysicalEndProjection G true q)

theorem actualPhysicalBranchDomain_open (q0 : physicalEndOpen G true) :
    IsOpen (actualPhysicalBranchDomain x d G n q0) :=
  (actualBoundaryBranchChart x d n _).open_target.preimage
    (actualPhysicalEndProjection G true).continuous

theorem actualPhysicalBranchDomain_center (q0 : physicalEndOpen G true) :
    q0∈actualPhysicalBranchDomain x d G n q0 := by
  let b := actualPhysicalEndProjection G true q0
  obtain ⟨ha,he⟩ := actualBoundaryBranchChart_spec x d n b
  have hm := (actualBoundaryBranchChart x d n b).map_source ha
  change b∈(actualBoundaryBranchChart x d n b).target
  rw [←he] at hm
  exact hm

theorem actualPhysicalBoundaryBranch_projection (q0 q : physicalEndOpen G true)
    (hq : q∈actualPhysicalBranchDomain x d G n q0) :
    actualBoundaryCoverProjection x d n (actualPhysicalBoundaryBranch x d G n q0 q)=
      actualPhysicalEndProjection G true q := by
  rw [(actualBoundaryBranchChart_spec x d n (actualPhysicalEndProjection G true q0)).2]
  exact (actualBoundaryBranchChart x d n _).right_inv hq

theorem actualPhysicalBoundaryBranch_continuousOn (q0 : physicalEndOpen G true) :
    ContinuousOn (actualPhysicalBoundaryBranch x d G n q0)
      (actualPhysicalBranchDomain x d G n q0) :=
  (actualBoundaryBranchChart x d n _).continuousOn_symm.comp
    (actualPhysicalEndProjection G true).continuous.continuousOn (fun _ h=>h)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualPhysicalBranchDomain_center
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualPhysicalBoundaryBranch_projection
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualPhysicalBoundaryBranch_continuousOn
