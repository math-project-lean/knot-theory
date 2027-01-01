import KnotHolonomy.ContractRevision20261109.SourceIntegerRationalConnecting001

/-! The actual original manuscript cokernel maps to the same rational
TopPair quotient. The original quotient and connecting maps are retained;
the two relative-complex implementations are not identified by assertion. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261109.SourceOriginalRelativeRational001
open DifferentialGeometry.Topology
open SourceIntegerRationalChain001 SourceRationalRestrictionHomology001
open SourceIntegerRationalHomology001 SourceIntegerRationalRelativeChain001
open SourceIntegerRationalComplexCycles001 SourceIntegerRationalConnecting001
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

abbrev originalSubsetPair (A : Set X) : TopPair.{u} :=
  TopPair.ofSubset (X:=TopCat.of X) A

def originalRelativeRationalChainMap (A : Set X) :
    integralRelativeChains A ⟶ restrictedComplex
      ((originalSubsetPair A).singularChainComplex rationalCoefficient) :=
  cokernel.desc _
    (integerRationalChainMap (TopCat.toSSet.obj (TopCat.of X)) ≫
      rationalRestrictionChainFunctor.map
        ((originalSubsetPair A).singularChainComplexπ rationalCoefficient))
    (integerRationalAmbient_relative_zero (originalSubsetPair A))

@[reassoc] theorem originalRelativeRationalChainMap_π (A : Set X) :
    (integralRelativeChainSequence A).g ≫ originalRelativeRationalChainMap A=
      integerRationalChainMap (TopCat.toSSet.obj (TopCat.of X)) ≫
        rationalRestrictionChainFunctor.map
          ((originalSubsetPair A).singularChainComplexπ rationalCoefficient) :=
  cokernel.π_desc _ _ _

@[reassoc] theorem originalRelativeRationalChainMap_naturality
    (f : C(X,Y)) {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B) :
    integralRelativeChainMap f hf ≫ originalRelativeRationalChainMap B=
      originalRelativeRationalChainMap A ≫ rationalRestrictionChainFunctor.map
        (TopPair.singularChainComplexMap (TopPair.ofSubsetMap (TopCat.ofHom f) hf)
          rationalCoefficient) := by
  letI : Epi (integralRelativeChainSequence A).g :=
    (integralRelativeChainSequence_shortExact A).epi_g
  apply (cancel_epi (integralRelativeChainSequence A).g).1
  let fZ:=integralSingularChainMap f
  let fQ:=SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) rationalCoefficient
  let fp:=TopPair.ofSubsetMap (TopCat.ofHom f) hf
  have hZ : fZ ≫ (integralRelativeChainSequence B).g=
      (integralRelativeChainSequence A).g ≫ integralRelativeChainMap f hf :=
    (integralRelativeSequenceMap f hf).comm₂₃
  have hQ : fQ ≫ (originalSubsetPair B).singularChainComplexπ rationalCoefficient=
      (originalSubsetPair A).singularChainComplexπ rationalCoefficient ≫
        TopPair.singularChainComplexMap fp rationalCoefficient :=
    TopPair.singularChainComplexπ_pair_naturality fp rationalCoefficient
  calc
    _ = ((integralRelativeChainSequence A).g ≫ integralRelativeChainMap f hf) ≫
        originalRelativeRationalChainMap B := (Category.assoc _ _ _).symm
    _ = (fZ ≫ (integralRelativeChainSequence B).g) ≫ originalRelativeRationalChainMap B :=
      congrArg (fun g=>g ≫ originalRelativeRationalChainMap B) hZ.symm
    _ = fZ ≫ ((integralRelativeChainSequence B).g ≫ originalRelativeRationalChainMap B) :=
      Category.assoc _ _ _
    _ = fZ ≫ (integerRationalChainMap (TopCat.toSSet.obj (TopCat.of Y)) ≫
        rationalRestrictionChainFunctor.map
          ((originalSubsetPair B).singularChainComplexπ rationalCoefficient)) :=
      congrArg (fun g=>fZ ≫ g) (originalRelativeRationalChainMap_π B)
    _ = (fZ ≫ integerRationalChainMap (TopCat.toSSet.obj (TopCat.of Y))) ≫
        rationalRestrictionChainFunctor.map
          ((originalSubsetPair B).singularChainComplexπ rationalCoefficient) :=
      (Category.assoc _ _ _).symm
    _ = (integerRationalChainMap (TopCat.toSSet.obj (TopCat.of X)) ≫
        rationalRestrictionChainFunctor.map fQ) ≫ rationalRestrictionChainFunctor.map
          ((originalSubsetPair B).singularChainComplexπ rationalCoefficient) :=
      congrArg (fun g=>g ≫ rationalRestrictionChainFunctor.map
        ((originalSubsetPair B).singularChainComplexπ rationalCoefficient))
        (integerRationalChainMap_naturality (TopCat.toSSet.map (TopCat.ofHom f)))
    _ = integerRationalChainMap (TopCat.toSSet.obj (TopCat.of X)) ≫
        rationalRestrictionChainFunctor.map (fQ ≫
          (originalSubsetPair B).singularChainComplexπ rationalCoefficient) := by
      rw [Functor.map_comp,Category.assoc]
    _ = integerRationalChainMap (TopCat.toSSet.obj (TopCat.of X)) ≫
        rationalRestrictionChainFunctor.map
          ((originalSubsetPair A).singularChainComplexπ rationalCoefficient ≫
            TopPair.singularChainComplexMap fp rationalCoefficient) :=
      congrArg (fun g=>integerRationalChainMap (TopCat.toSSet.obj (TopCat.of X)) ≫
        rationalRestrictionChainFunctor.map g) hQ
    _ = (integerRationalChainMap (TopCat.toSSet.obj (TopCat.of X)) ≫
        rationalRestrictionChainFunctor.map
          ((originalSubsetPair A).singularChainComplexπ rationalCoefficient)) ≫
        rationalRestrictionChainFunctor.map (TopPair.singularChainComplexMap fp rationalCoefficient) := by
      rw [Functor.map_comp,Category.assoc]
    _ = ((integralRelativeChainSequence A).g ≫ originalRelativeRationalChainMap A) ≫
        rationalRestrictionChainFunctor.map (TopPair.singularChainComplexMap fp rationalCoefficient) :=
      congrArg (fun g=>g ≫ rationalRestrictionChainFunctor.map
        (TopPair.singularChainComplexMap fp rationalCoefficient)) (originalRelativeRationalChainMap_π A).symm
    _ = _ := Category.assoc _ _ _

def originalRelativeRationalHomologyMap (A : Set X) (n : ℕ) :
    integralRelativeHomology n A ⟶ rationalRestriction.obj
      ((originalSubsetPair A).singularHomology rationalCoefficient n) :=
  coefficientComplexHomology (originalRelativeRationalChainMap A) n

@[reassoc] theorem originalRelativeRationalHomologyMap_π (A : Set X) (n : ℕ) :
    HomologicalComplex.homologyMap (integralRelativeChainSequence A).g n ≫
        originalRelativeRationalHomologyMap A n=
      integerRationalHomologyMap (TopCat.toSSet.obj (TopCat.of X)) n ≫
        rationalRestriction.map (HomologicalComplex.homologyMap
          ((originalSubsetPair A).singularChainComplexπ rationalCoefficient) n) := by
  have h:=congrArg (fun g=>HomologicalComplex.homologyMap g n) (originalRelativeRationalChainMap_π A)
  simp only [HomologicalComplex.homologyMap_comp] at h
  unfold originalRelativeRationalHomologyMap coefficientComplexHomology integerRationalHomologyMap
  rw [←Category.assoc,h,Category.assoc,restrictionHomologyIso_naturality,Category.assoc]

@[reassoc] theorem originalRelativeRationalHomologyMap_naturality
    (f : C(X,Y)) {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B) (n : ℕ) :
    HomologicalComplex.homologyMap (integralRelativeChainMap f hf) n ≫
        originalRelativeRationalHomologyMap B n=
      originalRelativeRationalHomologyMap A n ≫ rationalRestriction.map
        (TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom f) hf)
          rationalCoefficient n) := by
  have h:=congrArg (fun g=>HomologicalComplex.homologyMap g n)
    (originalRelativeRationalChainMap_naturality f hf)
  simp only [HomologicalComplex.homologyMap_comp] at h
  unfold originalRelativeRationalHomologyMap coefficientComplexHomology
  rw [←Category.assoc,h,Category.assoc,restrictionHomologyIso_naturality,Category.assoc]

@[reassoc] theorem originalRelativeRationalHomologyMap_δ (A : Set X) (n : ℕ) :
    (integralRelativeChainSequence_shortExact A).δ (n+1) n rfl ≫
        integerRationalHomologyMap (TopCat.toSSet.obj (TopCat.of A)) n=
      originalRelativeRationalHomologyMap A (n+1) ≫ rationalRestriction.map
        ((originalSubsetPair A).singularHomologyδ rationalCoefficient (n+1) n rfl) := by
  exact coefficientComplexConnecting
    (integralRelativeChainSequence_shortExact A)
    ((originalSubsetPair A).shortExact_singularChainComplexShortComplex rationalCoefficient)
    (integerRationalChainMap (TopCat.toSSet.obj (TopCat.of A)))
    (integerRationalChainMap (TopCat.toSSet.obj (TopCat.of X)))
    (originalRelativeRationalChainMap A)
    (integerRationalChainMap_naturality (TopCat.toSSet.map (TopCat.ofHom (singularSubspaceInclusion A))))
    (originalRelativeRationalChainMap_π A) (n+1) n rfl

#print axioms originalRelativeRationalHomologyMap_naturality
#print axioms originalRelativeRationalHomologyMap_δ
end KnotHolonomy.ContractRevision20261109.SourceOriginalRelativeRational001
