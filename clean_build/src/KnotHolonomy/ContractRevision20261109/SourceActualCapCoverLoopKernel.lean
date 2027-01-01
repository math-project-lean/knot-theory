import KnotHolonomy.ContractRevision20261109.SourceActualCapPositiveDeck
import KnotHolonomy.ContractRevision20261109.SourceCapPointMeridianCharacter
import KnotHolonomy.ContractRevision20261109.SourceCoveringLoopCriterion

/-!
The actual induced fundamental-group range of the SAME original cyclic
cap cover is exactly the kernel of its supplied integral linking character
modulo n. At a point reached by any actual path, a loop closes precisely
when its actual linking character there vanishes modulo n. These statements
are computed from literal path lifting and the actual subgroup quotient;
no covering classification or local character is taken as an input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapCoverLoopKernel
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapPositiveMeridian
open SourceActualCapMeridianClock SourcePositiveMeridianCharacter SourceCapPointMeridianCharacter
open SourceActualCapComplementConnected SourceActualCapComplementLocalTopology
open SourceActualCapCyclicCover SourceActualCapCyclicFibers SourceActualCapPositiveDeck
open SourceSubgroupFiberCoordinates SourceSubgroupCoverMonodromy SourceCoveringLoopCriterion
open TauCeti TauCeti.UniversalCover

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

local instance : LocallyPathConnectedSpace (SourceCapComplement x d) :=
  sourceCapComplement_locallyPathConnected x d
local instance : SemilocallySimplyConnectedSpace (SourceCapComplement x d) :=
  capComplement_semilocallySimplyConnected x d

theorem capCyclic_monodromy_basepoint (n : ℕ)
    (g : FundamentalGroup (SourceCapComplement x d) (capMeridianBasepoint x d)) :
    (capCyclicCoverProjection_isCovering x d n).monodromy g.toPath
      (capCyclicBasepointFiber x d n)=capCyclicBaseFiberPoint x d n g := by
  apply Subtype.ext
  have h := subgroupProjection_monodromy_basepoint (capMeridianBasepoint x d)
    (capCyclicSubgroup x d n) g
  rw [basepointLift_coe] at h
  exact h

theorem capCyclic_monodromy_basepoint_fixed_iff (n : ℕ)
    (g : FundamentalGroup (SourceCapComplement x d) (capMeridianBasepoint x d)) :
    (capCyclicCoverProjection_isCovering x d n).monodromy g.toPath
      (capCyclicBasepointFiber x d n)=capCyclicBasepointFiber x d n ↔
      capModuloCharacter x d n g=1 := by
  rw [capCyclic_monodromy_basepoint]
  have ho : capCyclicBaseFiberPoint x d n 1=capCyclicBasepointFiber x d n :=
    Subtype.ext (capCyclicBaseFiberPoint_one x d n)
  rw [←ho]
  change inverseOrbitFiberPoint _ _ _ g=inverseOrbitFiberPoint _ _ _ 1 ↔ _
  rw [inverseOrbitFiberPoint_eq_iff,map_one]

theorem capCyclic_induced_range (n : ℕ) :
    (FundamentalGroup.mapOfEq (x := capCyclicCoverBasepoint x d n)
      ⟨capCyclicCoverProjection x d n,capCyclicCoverProjection_continuous x d n⟩
      (capCyclicCoverProjection_basepoint x d n)).range=capCyclicSubgroup x d n := by
  ext g
  rw [loop_mem_projection_range_iff (capCyclicCoverProjection_isCovering x d n)
    (capMeridianBasepoint x d) (capCyclicBasepointFiber x d n)]
  exact capCyclic_monodromy_basepoint_fixed_iff x d n g

theorem capCyclic_transported_monodromy_fixed_iff (n : ℕ)
    {b : SourceCapComplement x d} (γ : Path (capMeridianBasepoint x d) b)
    (g : FundamentalGroup (SourceCapComplement x d) b) :
    (capCyclicCoverProjection_isCovering x d n).monodromy g.toPath
      ((capCyclicCoverProjection_isCovering x d n).monodromy
        (Path.Homotopic.Quotient.mk γ) (capCyclicBasepointFiber x d n))=
      (capCyclicCoverProjection_isCovering x d n).monodromy
        (Path.Homotopic.Quotient.mk γ) (capCyclicBasepointFiber x d n) ↔
    (((Multiplicative.toAdd (capLinkingCharacterAt x d b g) : ℤ) : ZMod n)=0) := by
  rw [monodromy_transported_loop_fixed_iff]
  have he : (FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm g).toPath=
      (Path.Homotopic.Quotient.mk γ).trans
        (g.toPath.trans (Path.Homotopic.Quotient.mk γ).symm) := by
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_symm,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
  rw [←he,capCyclic_monodromy_basepoint_fixed_iff,capModuloCharacter_value]
  change (((Multiplicative.toAdd (capLinkingCharacterAt x d (capMeridianBasepoint x d)
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm g)) : ℤ) : ZMod n)=0) ↔ _
  rw [capLinkingCharacterAt_baseChange]

#print axioms capCyclic_monodromy_basepoint_fixed_iff
#print axioms capCyclic_induced_range
#print axioms capCyclic_transported_monodromy_fixed_iff
end KnotHolonomy.ContractRevision20261109.SourceActualCapCoverLoopKernel
