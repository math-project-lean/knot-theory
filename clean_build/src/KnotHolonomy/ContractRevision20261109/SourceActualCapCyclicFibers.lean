import KnotHolonomy.ContractRevision20261109.SourceActualCapCyclicCover
import KnotHolonomy.ContractRevision20261109.SourceSubgroupFiberCoordinates

/-!
Every literal fibre of the SAME actual cap complement covering has exactly
n points for n>0. The base fibre has an explicit residue coordinate: the
class of an actual based path g has coordinate +lambda(g) modulo n.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapCyclicFibers
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapPositiveMeridian
open SourceActualCapMeridianClock SourcePositiveMeridianCharacter
open SourceActualCapComplementConnected SourceActualCapCyclicCover
open SourceSubgroupFiberCoordinates TauCeti TauCeti.UniversalCover

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capUniversalPoint (y : SourceCapComplement x d) : UniversalCover (capMeridianBasepoint x d) :=
  letI := sourceCapComplement_pathConnected x d
  ⟨y,Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (capMeridianBasepoint x d) y)⟩

def capCyclicFiberEquiv (n : ℕ) (y : SourceCapComplement x d) :
    Multiplicative (ZMod n) ≃ capCyclicCoverProjection x d n ⁻¹' {y} :=
  subgroupProjectionFiberEquiv (capMeridianBasepoint x d) (capModuloCharacter x d n)
    (capUniversalPoint x d y) (capModuloCharacter_surjective x d n)

theorem capCyclicFiber_card (n : ℕ) (hn : 0<n) (y : SourceCapComplement x d) :
    Nat.card (capCyclicCoverProjection x d n ⁻¹' {y})=n := by
  letI : NeZero n := ⟨hn.ne'⟩
  calc
    Nat.card (capCyclicCoverProjection x d n ⁻¹' {y}) = Nat.card (Multiplicative (ZMod n)) :=
      (Nat.card_congr (capCyclicFiberEquiv x d n y)).symm
    _ = Nat.card (ZMod n) := Nat.card_congr Multiplicative.toAdd
    _ = n := by rw [Nat.card_eq_fintype_card,ZMod.card]

theorem capCyclicFiber_finite (n : ℕ) (hn : 0<n) (y : SourceCapComplement x d) :
    Finite (capCyclicCoverProjection x d n ⁻¹' {y}) := by
  letI : NeZero n := ⟨hn.ne'⟩
  exact Finite.of_equiv (Multiplicative (ZMod n)) (capCyclicFiberEquiv x d n y)

def capUniversalBase : UniversalCover (capMeridianBasepoint x d) :=
  ⟨capMeridianBasepoint x d,Path.Homotopic.Quotient.refl (capMeridianBasepoint x d)⟩

def capCyclicBaseFiberEquiv (n : ℕ) :
    Multiplicative (ZMod n) ≃ capCyclicCoverProjection x d n ⁻¹' {capMeridianBasepoint x d} :=
  subgroupProjectionFiberEquiv (capMeridianBasepoint x d) (capModuloCharacter x d n)
    (capUniversalBase x d) (capModuloCharacter_surjective x d n)

def capCyclicBaseFiberPoint (n : ℕ)
    (g : FundamentalGroup (SourceCapComplement x d) (capMeridianBasepoint x d)) :
    capCyclicCoverProjection x d n ⁻¹' {capMeridianBasepoint x d} :=
  inverseOrbitFiberPoint (capMeridianBasepoint x d) (capModuloCharacter x d n)
    (capUniversalBase x d) g

theorem capCyclicBaseFiberPoint_actualPath (n : ℕ)
    (g : FundamentalGroup (SourceCapComplement x d) (capMeridianBasepoint x d)) :
    (capCyclicBaseFiberPoint x d n g).val =
      subgroupQuotientMap (capMeridianBasepoint x d) (capCyclicSubgroup x d n)
        (UniversalCover.mk (capMeridianBasepoint x d) g.toPath) := by
  change subgroupQuotientMap _ _ (g⁻¹ • UniversalCover.mk _ (Path.Homotopic.Quotient.refl _)) = _
  rw [inv_smul_mk,Path.Homotopic.Quotient.trans_refl]
  rfl

theorem capCyclicBaseFiberPoint_one (n : ℕ) :
    (capCyclicBaseFiberPoint x d n 1).val=capCyclicCoverBasepoint x d n := by
  change subgroupQuotientMap _ _ ((1 : FundamentalGroup (SourceCapComplement x d)
    (capMeridianBasepoint x d))⁻¹ • capUniversalBase x d)=_
  rw [inv_one,one_smul]
  rfl

def capCyclicBaseCoordinate (n : ℕ)
    (e : capCyclicCoverProjection x d n ⁻¹' {capMeridianBasepoint x d}) : ZMod n :=
  Multiplicative.toAdd ((capCyclicBaseFiberEquiv x d n).symm e)

theorem capCyclicBaseCoordinate_actualPath (n : ℕ)
    (g : FundamentalGroup (SourceCapComplement x d) (capMeridianBasepoint x d)) :
    capCyclicBaseCoordinate x d n (capCyclicBaseFiberPoint x d n g)=
      ((Multiplicative.toAdd (capLinkingCharacter x d g) : ℤ) : ZMod n) := by
  have h := subgroupProjectionFiberEquiv_coordinate (capMeridianBasepoint x d)
    (capModuloCharacter x d n) (capUniversalBase x d) (capModuloCharacter_surjective x d n) g
  exact congrArg Multiplicative.toAdd h

theorem capCyclicBaseCoordinate_positiveMeridian (n : ℕ) :
    capCyclicBaseCoordinate x d n (capCyclicBaseFiberPoint x d n (capPositiveMeridianClass x d))=
      (1 : ZMod n) := by
  rw [capCyclicBaseCoordinate_actualPath,capLinkingCharacter_positive]
  simp

#print axioms capCyclicFiberEquiv
#print axioms capCyclicFiber_card
#print axioms capCyclicBaseFiberPoint_actualPath
#print axioms capCyclicBaseCoordinate_positiveMeridian
end KnotHolonomy.ContractRevision20261109.SourceActualCapCyclicFibers
