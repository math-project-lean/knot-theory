import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentNumberedSheets
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapSlitContraction SourceActualCapCyclicFibers
open SourceCapBranchedCarrier SourceActualCapPositiveDeck SourceActualCapCyclicCover
open SourceSubgroupFiberCoordinates SourceSubgroupDeck
open SourceActualCapPositiveMeridian SourceActualCapMeridianClock
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def currentRadialPositiveDeck (e : CurrentRadialOriginFiber x d n) :
    CurrentRadialOriginFiber x d n :=
  ⟨capPositiveDeck x d n e.val,(capPositiveDeck_projection x d n e.val).trans e.property⟩

theorem currentRadialResidue_positiveDeck (e : CurrentRadialOriginFiber x d n) :
    currentRadialResidueEquiv x d n (currentRadialPositiveDeck x d n e) =
      currentRadialResidueEquiv x d n e + 1 := by
  let y := sourceCapSlitInclusion x d (sourceCapSlitOrigin x d)
  have h := subgroupProjectionFiberEquiv_action (capMeridianBasepoint x d)
    (capModuloCharacter x d n) (capUniversalPoint x d y) (capModuloCharacter_surjective x d n)
    (capPositiveMeridianClass x d)⁻¹ e
  rw [map_inv,inv_inv,capModuloCharacter_positive] at h
  exact congrArg Multiplicative.toAdd h

theorem currentNumberedRadialSheet_positiveDeck (j : Fin n) :
    letI : NeZero n := ⟨hn.ne'⟩
    currentRadialPositiveDeck x d n (currentNumberedRadialSheet x d n hn j) =
      currentNumberedRadialSheet x d n hn (j+1) := by
  letI : NeZero n := ⟨hn.ne'⟩
  apply (currentRadialResidueEquiv x d n).injective
  rw [currentRadialResidue_positiveDeck,currentNumberedRadialSheet_residue,currentNumberedRadialSheet_residue,
    map_add,map_one]

#print axioms currentRadialResidue_positiveDeck
#print axioms currentNumberedRadialSheet_positiveDeck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
