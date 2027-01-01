import PD081057RelativeCapShortV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

theorem original_iso_cast_source {C : Type*} [Category C] {X X' Y : C}
    (h : X = X') (I : X ≅ Y) :
    (cast (congrArg (fun Z => Z ≅ Y) h) I).hom = eqToHom h.symm ≫ I.hom := by
  cases h
  simp

theorem originalEmptyChainEquality (Y : TopCat.{0}) :
    (TopPair.toSSetPair.obj (TopPair.ofSubset (X:=Y) (Set.univ : Set Y)ᶜ)).chainComplex coeff =
      relativeChains Y ∅ :=
  congrArg (fun A : Set Y => (TopPair.toSSetPair.obj (TopPair.ofSubset (X:=Y) A)).chainComplex coeff) (compl_univ)

def originalEmptyChainIso (Y : TopCat.{0}) : awQChains Y ≅ relativeChains Y ∅ :=
  (PD06.univProjChainIso Y).trans (eqToIso (originalEmptyChainEquality Y))

theorem original_projection_cast (Y : TopCat.{0}) (A B : Set Y) (h : A = B) :
    (TopPair.toSSetPair.obj (subsetPair Y A)).chainComplexπ coeff ≫
      eqToHom (congrArg (fun A : Set Y => (TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff) h) =
      (TopPair.toSSetPair.obj (subsetPair Y B)).chainComplexπ coeff := by
  cases h
  simp

theorem originalEmptyChainIso_hom (Y : TopCat.{0}) :
    (originalEmptyChainIso Y).hom = (TopPair.toSSetPair.obj (subsetPair Y ∅)).chainComplexπ coeff := by
  change (TopPair.toSSetPair.obj (subsetPair Y (Set.univ : Set Y)ᶜ)).chainComplexπ coeff ≫
    eqToHom (originalEmptyChainEquality Y) = _
  exact original_projection_cast Y _ _ compl_univ

theorem originalEmptyChainIso_inverse_homology (Y : TopCat.{0}) (q : ℕ) :
    HomologicalComplex.homologyMap (originalEmptyChainIso Y).inv q =
      (originalAbsoluteOutputIso Y q).hom := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) q
  have ht := original_iso_cast_source (congrArg (fun C => C.homology q) (originalEmptyChainEquality Y))
    (PD06.absoluteToUnivSupport Y q).symm
  change _ = (cast (congrArg (fun C => C ≅ (awQChains Y).homology q)
    (congrArg (fun C => C.homology q) (originalEmptyChainEquality Y))) (PD06.absoluteToUnivSupport Y q).symm).hom
  rw [ht]
  change H.map (_ ≫ _) = _
  rw [Functor.map_comp]
  change H.map (eqToHom (originalEmptyChainEquality Y).symm) ≫
    H.map (PD06.univProjChainIso Y).inv = _
  rw [original_functor_transport]
  rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
