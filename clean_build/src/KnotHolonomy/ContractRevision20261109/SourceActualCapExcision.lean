import KnotHolonomy.ContractRevision20261109.SourceActualCapNormalTubePair
import TauCeti.AlgebraicTopology.Singular.Excision

/-!
The two actual excision maps for the SAME original cap.  Both open
neighbourhoods and both closed divisors are supplied internally.  Their
relative homologies are identified by the actual positive normal tube.
This is not yet the Thom generator or the positive-meridian character.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open CategoryTheory Limits Set

universe v u

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapExcision
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapUniformInjectivity
open SourceActualCapOpenNormalTube SourceActualCapNormalTubePair

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

abbrev capProductPuncturedPair : TopPair :=
  TopPair.ofSubset (X := TopCat.of (CapNormalSource x)) (capZeroNormalSection x)ᶜ

abbrev capBallPuncturedPair : TopPair :=
  TopPair.ofSubset (X := TopCat.of SeifertRadialPushIn.ClosedBall4) (capDivisorInBall x d)ᶜ

abbrev capPositiveTubePuncturedPair : TopPair :=
  TopPair.interPair (X := TopCat.of (CapNormalSource x))
    (capPositiveOpenNormalDomain x d) (capZeroNormalSection x)ᶜ

abbrev capImagePuncturedPair : TopPair :=
  TopPair.interPair (X := TopCat.of SeifertRadialPushIn.ClosedBall4)
    (capOpenNormalImage x d) (capDivisorInBall x d)ᶜ

def capPositiveTubePairIso :
    capPositiveTubePuncturedPair x d ≅ capImagePuncturedPair x d :=
  TopPair.ofSubsetIso (capPositiveOpenNormalHomeomorph x d)
    (fun q => (not_congr (capPositiveNormalTube_pair x d q)).symm)

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

theorem capProductExcision_isIso (n : ℕ) :
    IsIso (TopPair.singularHomologyMap
      (TopPair.excisionMap (X := TopCat.of (CapNormalSource x))
        (capPositiveOpenNormalDomain x d) (capZeroNormalSection x)ᶜ) R n) :=
  TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset R
    (capPositiveOpenNormalDomain_isOpen x d) (capZeroNormalSection_isClosed x)
    (capZeroNormalSection_subset_positiveDomain x d) n

theorem capBallExcision_isIso (n : ℕ) :
    IsIso (TopPair.singularHomologyMap
      (TopPair.excisionMap (X := TopCat.of SeifertRadialPushIn.ClosedBall4)
        (capOpenNormalImage x d) (capDivisorInBall x d)ᶜ) R n) :=
  TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset R
    (capOpenNormalImage_isOpen x d) (capDivisorInBall_isClosed x d)
    (capDivisorInBall_subset_openImage x d) n

def capPositiveTubeHomologyIso (n : ℕ) :
    (capPositiveTubePuncturedPair x d).singularHomology R n ≅
      (capImagePuncturedPair x d).singularHomology R n where
  hom := TopPair.singularHomologyMap (capPositiveTubePairIso x d).hom R n
  inv := TopPair.singularHomologyMap (capPositiveTubePairIso x d).inv R n
  hom_inv_id := by
    rw [← TopPair.singularHomologyMap_comp, Iso.hom_inv_id,
      TopPair.singularHomologyMap_id]
  inv_hom_id := by
    rw [← TopPair.singularHomologyMap_comp, Iso.inv_hom_id,
      TopPair.singularHomologyMap_id]

def capBallProductRelativeHomologyIso (n : ℕ) :
    (capBallPuncturedPair x d).singularHomology R n ≅
      (capProductPuncturedPair x).singularHomology R n := by
  letI := capProductExcision_isIso x d R n
  letI := capBallExcision_isIso x d R n
  exact (asIso (TopPair.singularHomologyMap
      (TopPair.excisionMap (X := TopCat.of SeifertRadialPushIn.ClosedBall4)
        (capOpenNormalImage x d) (capDivisorInBall x d)ᶜ) R n)).symm ≪≫
    (capPositiveTubeHomologyIso x d R n).symm ≪≫
    asIso (TopPair.singularHomologyMap
      (TopPair.excisionMap (X := TopCat.of (CapNormalSource x))
        (capPositiveOpenNormalDomain x d) (capZeroNormalSection x)ᶜ) R n)

#print axioms capProductExcision_isIso
#print axioms capBallExcision_isIso
#print axioms capPositiveTubeHomologyIso
#print axioms capBallProductRelativeHomologyIso

end KnotHolonomy.ContractRevision20261109.SourceActualCapExcision
