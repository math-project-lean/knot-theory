import KnotHolonomy.ContractRevision20261109.SourceActualCapSlitSheets
import KnotHolonomy.ContractRevision20261109.SourceActualCapPositiveDeck

/-! The actual positive deck adds +1 at EVERY literal fibre, and carries
each actual slit sheet to the corresponding next sheet. No basepath,
longitude, or signed generator hypothesis is added. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapSlitDeck
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapPositiveMeridian
open SourceActualCapMeridianClock SourceActualCapComplementLocalTopology
open SourceActualCapCyclicCover SourceActualCapCyclicFibers SourceActualCapPositiveDeck
open SourceSubgroupFiberCoordinates SourceSubgroupDeck
open SourceActualCapSlitContraction SourceActualCapSlitTopology SourceActualCapSlitSheets
open SourceSimplyConnectedCoverSheets
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

local instance : LocallyPathConnectedSpace (SourceCapComplement x d) :=
  sourceCapComplement_locallyPathConnected x d
local instance : TauCeti.SemilocallySimplyConnectedSpace (SourceCapComplement x d) :=
  capComplement_semilocallySimplyConnected x d
local instance : SimplyConnectedSpace (SourceCapSlit x d) := sourceCapSlit_simplyConnected x d
local instance : LocallyPathConnectedSpace (SourceCapSlit x d) := sourceCapSlit_locallyPathConnected x d

def capCyclicFiberCoordinate (n : ℕ) (y : SourceCapComplement x d)
    (e : capCyclicCoverProjection x d n ⁻¹' {y}) : ZMod n :=
  Multiplicative.toAdd ((capCyclicFiberEquiv x d n y).symm e)

def capPositiveDeckFiber (n : ℕ) (y : SourceCapComplement x d)
    (e : capCyclicCoverProjection x d n ⁻¹' {y}) :
    capCyclicCoverProjection x d n ⁻¹' {y} :=
  ⟨capPositiveDeck x d n e.val,(capPositiveDeck_projection x d n e.val).trans e.property⟩

theorem capPositiveDeckFiber_coordinate (n : ℕ) (y : SourceCapComplement x d)
    (e : capCyclicCoverProjection x d n ⁻¹' {y}) :
    capCyclicFiberCoordinate x d n y (capPositiveDeckFiber x d n y e)=
      capCyclicFiberCoordinate x d n y e+1 := by
  have h := subgroupProjectionFiberEquiv_action (capMeridianBasepoint x d)
    (capModuloCharacter x d n) (capUniversalPoint x d y) (capModuloCharacter_surjective x d n)
    (capPositiveMeridianClass x d)⁻¹ e
  rw [map_inv,inv_inv,capModuloCharacter_positive] at h
  exact congrArg Multiplicative.toAdd h

def capSlitDeckIndex (n : ℕ) (e : CapSlitCoverFiber x d n) : CapSlitCoverFiber x d n :=
  capPositiveDeckFiber x d n _ e

def capSlitSheetCoordinate (n : ℕ) (e : CapSlitCoverFiber x d n) : ZMod n :=
  capCyclicFiberCoordinate x d n _ e

theorem capSlitDeckIndex_coordinate (n : ℕ) (e : CapSlitCoverFiber x d n) :
    capSlitSheetCoordinate x d n (capSlitDeckIndex x d n e)=capSlitSheetCoordinate x d n e+1 :=
  capPositiveDeckFiber_coordinate x d n _ e

def capPositiveDeckMap (n : ℕ) : C(CapCyclicComplementCover x d n,CapCyclicComplementCover x d n) :=
  ⟨capPositiveDeck x d n,(capPositiveDeck x d n).continuous⟩

theorem capPositiveDeck_slitSheet (n : ℕ) (e : CapSlitCoverFiber x d n) :
    (capPositiveDeckMap x d n).comp (capSlitSheet x d n e)=
      capSlitSheet x d n (capSlitDeckIndex x d n e) := by
  apply coveringSheet_unique (capCyclicCoverProjection_isCovering x d n)
    (sourceCapSlitInclusion x d) (sourceCapSlitOrigin x d) (capSlitDeckIndex x d n e)
  · change capPositiveDeck x d n (capSlitSheet x d n e (sourceCapSlitOrigin x d))=
      capPositiveDeck x d n e.val
    rw [capSlitSheet_base]
  · funext a
    change capCyclicCoverProjection x d n (capPositiveDeck x d n (capSlitSheet x d n e a))=_
    rw [capPositiveDeck_projection]
    exact congrFun (capSlitSheet_projection x d n e) a

theorem capPositiveDeck_slitSheet_value (n : ℕ) (e : CapSlitCoverFiber x d n)
    (a : SourceCapSlit x d) :
    capPositiveDeck x d n (capSlitSheet x d n e a)=
      capSlitSheet x d n (capSlitDeckIndex x d n e) a :=
  congrArg (fun F : C(SourceCapSlit x d,CapCyclicComplementCover x d n) => F a)
    (capPositiveDeck_slitSheet x d n e)

#print axioms capPositiveDeckFiber_coordinate
#print axioms capPositiveDeck_slitSheet
end KnotHolonomy.ContractRevision20261109.SourceActualCapSlitDeck
