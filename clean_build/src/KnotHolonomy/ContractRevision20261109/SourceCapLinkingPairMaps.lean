import KnotHolonomy.ContractRevision20261109.SourceActualCapExcision
import KnotHolonomy.ContractRevision20261109.SourceActualCapBoundedNormalFilling
import KnotHolonomy.ContractRevision20261109.SourcePuncturedComplexRadial

/-! Actual pair maps for the positive meridian. Every domain is the SAME
original cap, its already supplied positive normal tube, or the literal
punctured complex plane. The bounded filling supplies all admissions. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set
namespace KnotHolonomy.ContractRevision20261109.SourceCapLinkingPairMaps
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapUniformInjectivity SourceActualCapOpenNormalTube
open SourceActualCapNormalTubePair SourceActualCapPositiveMeridian
open SourceActualCapBoundedNormalFilling SourceActualCapExcision
open SourceContractiblePairBoundary SourcePuncturedComplexRadial

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capNormalComplex : C(CapNormalSource x, ℂ) where
  toFun q := (q.2.1 : ℂ) + (q.2.2 : ℂ) * Complex.I
  continuous_toFun := by fun_prop

theorem capNormalComplex_eq_zero_iff (q : CapNormalSource x) :
    capNormalComplex x q = 0 ↔ q.2 = 0 := by
  constructor
  · intro h
    apply Prod.ext
    · simpa [capNormalComplex] using congrArg Complex.re h
    · simpa [capNormalComplex] using congrArg Complex.im h
  · intro h
    change (q.2.1 : ℂ) + (q.2.2 : ℂ) * Complex.I = 0
    rw [h]
    simp

def capNormalProjectionPair : capProductPuncturedPair x ⟶ complexPuncturedPair :=
  TopPair.ofSubsetMap (TopCat.ofHom (capNormalComplex x)) (by
    intro q hq
    change q.2 ≠ 0 at hq
    change capNormalComplex x q ≠ 0
    exact fun h => hq ((capNormalComplex_eq_zero_iff x q).mp h))

def capBoundedFillingParameterPair (k : Circle) :
    complexPuncturedPair ⟶ capPositiveTubePuncturedPair x d :=
  TopPair.ofSubsetMap (TopCat.ofHom (capNormalFillingParameter x d k)) (by
    intro z hz
    change z ≠ 0 at hz
    change capBoundedNormalCoordinates x d z ≠ 0
    exact fun h => hz ((capBoundedNormalCoordinates_eq_zero_iff x d z).mp h))

def capProductExcisionPair : capPositiveTubePuncturedPair x d ⟶ capProductPuncturedPair x :=
  TopPair.excisionMap (X := TopCat.of (CapNormalSource x))
    (capPositiveOpenNormalDomain x d) (capZeroNormalSection x)ᶜ

def capBallExcisionPair : capImagePuncturedPair x d ⟶ capBallPuncturedPair x d :=
  TopPair.excisionMap (X := TopCat.of SeifertRadialPushIn.ClosedBall4)
    (capOpenNormalImage x d) (capDivisorInBall x d)ᶜ

def capBoundedFillingPair (k : Circle) : complexPuncturedPair ⟶ capBallPuncturedPair x d :=
  capBoundedFillingParameterPair x d k ≫ (capPositiveTubePairIso x d).hom ≫ capBallExcisionPair x d

def capBoundedScalingPair (k : Circle) : complexPuncturedPair ⟶ complexPuncturedPair :=
  capBoundedFillingParameterPair x d k ≫ capProductExcisionPair x d ≫ capNormalProjectionPair x

theorem capBoundedFillingPair_fst (k : Circle) (z : ℂ) :
    TopPair.Hom.fst (capBoundedFillingPair x d k) z = capNormalFilling x d k z := rfl

theorem capBoundedScalingPair_fst (k : Circle) (z : ℂ) :
    TopPair.Hom.fst (capBoundedScalingPair x d k) z =
      (capNormalFillingScale x d z : ℂ) * z :=
  capBoundedNormalCoordinates_complex x d z

theorem capBoundedFillingPair_unit (k c : Circle) :
    TopPair.Hom.snd (capBoundedFillingPair x d k) (unitCircleInclusion c) =
      capPositiveMeridian x d k c := by
  apply Subtype.ext
  exact capNormalFilling_unit x d k c

theorem capBoundedFillingPair_boundary (k : Circle) :
    (TopPair.Hom.snd (capBoundedFillingPair x d k)).hom.comp unitCircleInclusion =
      capPositiveMeridian x d k := by
  apply ContinuousMap.ext
  exact capBoundedFillingPair_unit x d k

theorem capBoundedScalingPair_unit (k c : Circle) :
    (TopPair.Hom.snd (capBoundedScalingPair x d k) (unitCircleInclusion c)).val =
      (capMeridianRadius x d : ℂ) * (c : ℂ) := by
  change TopPair.Hom.fst (capBoundedScalingPair x d k) (c : ℂ) = _
  rw [capBoundedScalingPair_fst, capNormalFillingScale_unit]

theorem capBoundedScalingPair_radial_boundary (k : Circle) :
    puncturedRadial.comp
      ((TopPair.Hom.snd (capBoundedScalingPair x d k)).hom.comp unitCircleInclusion) =
        ContinuousMap.id Circle := by
  apply ContinuousMap.ext
  intro c
  exact puncturedRadial_scaled_unit (capMeridianRadius x d) (capMeridianRadius_pos x d) c
    (TopPair.Hom.snd (capBoundedScalingPair x d k) (unitCircleInclusion c))
    (capBoundedScalingPair_unit x d k c)

#print axioms capNormalProjectionPair
#print axioms capBoundedFillingPair_boundary
#print axioms capBoundedScalingPair_radial_boundary
end KnotHolonomy.ContractRevision20261109.SourceCapLinkingPairMaps
