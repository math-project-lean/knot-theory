import P029SC28PDEta
import SC22DeckPairMap

/-! The literal original doubled positive deck, its first-copy square,
and naturality of excision of the physical fundamental class. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000
open CategoryTheory Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28.DoubleDeck
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261114.SourceCapFilledPositiveDeckHomeomorphism074
open DG01 DG01.RationalCap GC01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def homeomorph : ActualAuxiliaryDouble x d n hn ≃ₜ ActualAuxiliaryDouble x d n hn :=
  GC01.mapHomeomorph (actualBoundary x d n hn) (actualBoundary x d n hn)
    (capFilledPositiveDeckHomeomorph x d n hn)
    (SC22Deck.positiveDeck_boundary_iff x d n hn)

def topMap : doubleTop x d n hn ⟶ doubleTop x d n hn :=
  TopCat.ofHom ⟨homeomorph x d n hn, (homeomorph x d n hn).continuous⟩

theorem map_copy (side : Bool) (p : CapFilledCarrier x d n) :
    topMap x d n hn (inclusion (actualBoundary x d n hn) side p) =
      inclusion (actualBoundary x d n hn) side
        (SourceCapFullDiskTransition.capFilledPositiveDeck x d n p) := rfl

def pairMap : actualDoublePair x d n hn ⟶ actualDoublePair x d n hn :=
  TopPair.ofSubsetMap (topMap x d n hn) (by
    rintro p ⟨q, rfl⟩
    exact ⟨SourceCapFullDiskTransition.capFilledPositiveDeck x d n q, rfl⟩)

abbrev capMap : actualCapPair x d n hn ⟶ actualCapPair x d n hn :=
  SC22Deck.positiveTopPairMap x d n hn

theorem firstCopy_square :
    capMap x d n hn ≫ actualFirstCopyPair x d n hn =
      actualFirstCopyPair x d n hn ≫ pairMap x d n hn := by
  apply TopPair.hom_ext_of_fst
  rfl

abbrev capH (q : ℕ) := TopPair.singularHomologyMap (capMap x d n hn) coeff q
abbrev pairH (q : ℕ) := TopPair.singularHomologyMap (pairMap x d n hn) coeff q
abbrev absoluteH (q : ℕ) := HomologicalComplex.homologyMap (qPush (topMap x d n hn)) q
abbrev forgetH (q : ℕ) := HomologicalComplex.homologyMap
  (forgetChain (actualDoublePair x d n hn)) q

theorem firstCopy_homology_square (q : ℕ) :
    capH x d n hn q ≫ (originalFirstCopyHomologyIso x d n hn q).hom =
      (originalFirstCopyHomologyIso x d n hn q).hom ≫ pairH x d n hn q := by
  have h := congrArg (fun f => (TopPair.singularHomologyFunctor coeff q).map f)
    (firstCopy_square x d n hn)
  simp only [Functor.map_comp] at h
  exact h

theorem forget_homology_square (q : ℕ) :
    absoluteH x d n hn q ≫ forgetH x d n hn q =
      forgetH x d n hn q ≫ pairH x d n hn q := by
  have h := SSetPair.chainComplexπ_naturality coeff
    (TopPair.toSSetPair.map (pairMap x d n hn))
  have h' := congrArg (fun f =>
    (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) q).map f) h
  simp only [Functor.map_comp] at h'
  exact h'

/-- The original relative class is excision of the original doubled class;
its deck invariance therefore follows from doubled point normalization. -/
theorem relativeFundamental_fixed_of_double
    (h : (absoluteH x d n hn 4).hom (PD11.originalDoubleFundamentalClass x d n hn) =
      PD11.originalDoubleFundamentalClass x d n hn) :
    (capH x d n hn 4).hom (PD11.originalRelativeFundamentalClass x d n hn) =
      PD11.originalRelativeFundamentalClass x d n hn := by
  let E := originalFirstCopyHomologyIso x d n hn 4
  have hE : E.hom.hom (PD11.originalRelativeFundamentalClass x d n hn) =
      (forgetH x d n hn 4).hom (PD11.originalDoubleFundamentalClass x d n hn) := by
    exact E.toLinearEquiv.apply_symm_apply _
  apply E.toLinearEquiv.injective
  calc
    _ = (pairH x d n hn 4).hom (E.hom.hom
        (PD11.originalRelativeFundamentalClass x d n hn)) :=
      ConcreteCategory.congr_hom (firstCopy_homology_square x d n hn 4) _
    _ = (pairH x d n hn 4).hom ((forgetH x d n hn 4).hom
        (PD11.originalDoubleFundamentalClass x d n hn)) := congrArg _ hE
    _ = (forgetH x d n hn 4).hom ((absoluteH x d n hn 4).hom
        (PD11.originalDoubleFundamentalClass x d n hn)) :=
      (ConcreteCategory.congr_hom (forget_homology_square x d n hn 4) _).symm
    _ = (forgetH x d n hn 4).hom (PD11.originalDoubleFundamentalClass x d n hn) := congrArg _ h
    _ = _ := hE.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029SC28.DoubleDeck
