import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01ActualLocalOrientationSquare
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01RationalExtensionPairing
noncomputable section
set_option autoImplicit false
open CategoryTheory Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
open GC01 RationalCap
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def originalPointIso (p : CapFilledCarrier x d n) (hp : p ∉ actualBoundary x d n hn) (k : ℕ) := by
  letI := firstCopyLocal_iso x d n hn p hp k
  exact asIso (TopPair.singularHomologyMap (firstCopyLocalPair x d n hn p) coeff k)

private theorem inv_square {C : Type*} [Category C] {X Y X' Y' : C}
    (E : X ≅ Y) (L : X' ≅ Y') (c : X ⟶ X') (b : Y ⟶ Y') (h : c ≫ L.hom = E.hom ≫ b) :
    E.inv ≫ c = b ≫ L.inv := by
  have r := congrArg (fun t : X ⟶ Y' => E.inv ≫ t ≫ L.inv) h
  simpa only [Category.assoc,L.hom_inv_id,E.inv_hom_id_assoc,Category.comp_id] using r

theorem excision_at_point (p : CapFilledCarrier x d n) (hp : p ∉ actualBoundary x d n hn) (k : ℕ) :
    (originalFirstCopyHomologyIso x d n hn k).inv ≫
        TopPair.singularHomologyMap (capLocalize x d n hn p hp) coeff k =
      TopPair.singularHomologyMap (doubleLocalize x d n hn p hp) coeff k ≫
        (originalPointIso x d n hn p hp k).inv := by
  let F := TopPair.singularHomologyFunctor coeff k
  let E := originalFirstCopyHomologyIso x d n hn k
  let L := originalPointIso x d n hn p hp k
  let c := F.map (capLocalize x d n hn p hp)
  let b := F.map (doubleLocalize x d n hn p hp)
  have h : c ≫ L.hom = E.hom ≫ b := by
    exact (F.map_comp _ _).symm.trans
      ((congrArg F.map (pointSupportSquare x d n hn p hp)).trans (F.map_comp _ _))
  exact inv_square E L c b h

/-- The local H4 value of the excised original absolute double class is therefore
computed by the genuine first-copy local isomorphism at every cap interior point. -/
theorem excised_four_class_local_value (p : CapFilledCarrier x d n) (hp : p ∉ actualBoundary x d n hn)
    (Z : (awQChains (doubleTop x d n hn)).homology 4) :
    (TopPair.singularHomologyMap (capLocalize x d n hn p hp) coeff 4).hom
      ((exciseH4 x d n hn).hom Z) =
      (originalPointIso x d n hn p hp 4).inv.hom
        ((TopPair.singularHomologyMap (doubleLocalize x d n hn p hp) coeff 4).hom
          ((HomologicalComplex.homologyMap (forgetChain (actualDoublePair x d n hn)) 4).hom Z)) :=
  ConcreteCategory.congr_hom (excision_at_point x d n hn p hp 4)
    ((HomologicalComplex.homologyMap (forgetChain (actualDoublePair x d n hn)) 4).hom Z)
#print axioms excision_at_point
#print axioms excised_four_class_local_value
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
