import KnotHolonomy.ContractRevision20261109.SourceActualCapCyclicFibers
import KnotHolonomy.ContractRevision20261109.SourceSubgroupDeck
import KnotHolonomy.ContractRevision20261109.SourceSubgroupCoverMonodromy

/-!
The actual positive deck homeomorphism is the action of the inverse of the
SAME positive meridian. It preserves the literal projection and adds +1 to
the actual base-fibre residue coordinate. The actual lifted positive path
ends at this homeomorphism applied to the actual cover basepoint.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapPositiveDeck
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapPositiveMeridian
open SourceActualCapMeridianClock SourcePositiveMeridianCharacter
open SourceActualCapComplementConnected SourceActualCapComplementLocalTopology
open SourceActualCapCyclicCover SourceActualCapCyclicFibers
open SourceSubgroupFiberCoordinates SourceSubgroupDeck SourceSubgroupCoverMonodromy
open TauCeti TauCeti.UniversalCover

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

local instance : LocallyPathConnectedSpace (SourceCapComplement x d) :=
  sourceCapComplement_locallyPathConnected x d
local instance : SemilocallySimplyConnectedSpace (SourceCapComplement x d) :=
  capComplement_semilocallySimplyConnected x d

def capPositiveDeck (n : ℕ) : CapCyclicComplementCover x d n ≃ₜ CapCyclicComplementCover x d n :=
  quotientDeckHomeomorph (capMeridianBasepoint x d) (capModuloCharacter x d n)
    (capPositiveMeridianClass x d)⁻¹

theorem capPositiveDeck_projection (n : ℕ) (e : CapCyclicComplementCover x d n) :
    capCyclicCoverProjection x d n (capPositiveDeck x d n e)=capCyclicCoverProjection x d n e :=
  quotientAction_projection _ _ _ _

def capPositiveDeckBaseFiber (n : ℕ)
    (e : capCyclicCoverProjection x d n ⁻¹' {capMeridianBasepoint x d}) :
    capCyclicCoverProjection x d n ⁻¹' {capMeridianBasepoint x d} :=
  quotientFiberAction (capMeridianBasepoint x d) (capModuloCharacter x d n)
    (capUniversalBase x d) (capPositiveMeridianClass x d)⁻¹ e

theorem capPositiveDeckBaseFiber_value (n : ℕ)
    (e : capCyclicCoverProjection x d n ⁻¹' {capMeridianBasepoint x d}) :
    (capPositiveDeckBaseFiber x d n e).val=capPositiveDeck x d n e.val := rfl

theorem capPositiveDeck_coordinate_add_one (n : ℕ)
    (e : capCyclicCoverProjection x d n ⁻¹' {capMeridianBasepoint x d}) :
    capCyclicBaseCoordinate x d n (capPositiveDeckBaseFiber x d n e)=
      capCyclicBaseCoordinate x d n e+1 := by
  have h := subgroupProjectionFiberEquiv_action (capMeridianBasepoint x d)
    (capModuloCharacter x d n) (capUniversalBase x d) (capModuloCharacter_surjective x d n)
    (capPositiveMeridianClass x d)⁻¹ e
  rw [map_inv,inv_inv,capModuloCharacter_positive] at h
  exact congrArg Multiplicative.toAdd h

theorem capPositiveDeck_basepoint (n : ℕ) :
    capPositiveDeck x d n (capCyclicCoverBasepoint x d n)=
      (capCyclicBaseFiberPoint x d n (capPositiveMeridianClass x d)).val := rfl

def capCyclicBasepointFiber (n : ℕ) :
    capCyclicCoverProjection x d n ⁻¹' {capMeridianBasepoint x d} :=
  SubgroupQuotient.basepointFiber (capMeridianBasepoint x d) (capCyclicSubgroup x d n)

theorem capCyclicBasepointFiber_value (n : ℕ) :
    (capCyclicBasepointFiber x d n).val=capCyclicCoverBasepoint x d n := rfl

theorem capPositiveMeridian_monodromy (n : ℕ) :
    ((capCyclicCoverProjection_isCovering x d n).monodromy
      (capPositiveMeridianClass x d).toPath (capCyclicBasepointFiber x d n)).val=
      capPositiveDeck x d n (capCyclicCoverBasepoint x d n) := by
  have h := subgroupProjection_monodromy_basepoint (capMeridianBasepoint x d)
    (capCyclicSubgroup x d n) (capPositiveMeridianClass x d)
  rw [basepointLift_coe] at h
  exact h

theorem capPositiveMeridianPath_monodromy (n : ℕ) :
    ((capCyclicCoverProjection_isCovering x d n).monodromy
      (Path.Homotopic.Quotient.mk (capPositiveMeridianPath x d 1))
      (capCyclicBasepointFiber x d n)).val=
      capPositiveDeck x d n (capCyclicCoverBasepoint x d n) := by
  have h := capPositiveMeridian_monodromy x d n
  rw [capPositiveMeridianClass_path] at h
  exact h

#print axioms capPositiveDeck
#print axioms capPositiveDeck_coordinate_add_one
#print axioms capPositiveDeck_projection
#print axioms capPositiveMeridianPath_monodromy
end KnotHolonomy.ContractRevision20261109.SourceActualCapPositiveDeck
