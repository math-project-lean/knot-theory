import KnotHolonomy.ContractRevision20261109.SourceIntegerRationalHomology001
import KnotHolonomy.ContractRevision20261109.SourceRationalRelativeMembrane001

/-! The same coefficient map descends through the actual relative singular
chain quotient. Both ambient restriction and actual maps of pairs commute. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261109.SourceIntegerRationalRelativeChain001
open SourceIntegerRationalChain001 SourceRationalRestrictionHomology001
open SourceIntegerRationalHomology001
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
universe u

abbrev rationalRestrictionChainFunctor :
    ChainComplex (ModuleCat.{u} ℚ) ℕ ⥤ ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  rationalRestriction.mapHomologicalComplex (ComplexShape.down ℕ)

theorem integerRationalAmbient_relative_zero (P : TopPair.{u}) :
    SSet.chainComplexMap (TopCat.toSSet.map P.map) integerCoefficient ≫
      (integerRationalChainMap (TopCat.toSSet.obj P.fst) ≫
        rationalRestrictionChainFunctor.map (P.singularChainComplexπ rationalCoefficient))=0 := by
  rw [←Category.assoc,integerRationalChainMap_naturality,Category.assoc,
    ←rationalRestrictionChainFunctor.map_comp,
    TopPair.chainComplexMap_comp_singularChainComplexπ,Functor.map_zero,comp_zero]

def integerRationalRelativeChainMap (P : TopPair.{u}) :
    P.singularChainComplex integerCoefficient ⟶
      rationalRestrictionChainFunctor.obj (P.singularChainComplex rationalCoefficient) :=
  (P.isColimitCokernelCoforkSingularChainComplex integerCoefficient).desc
    (CokernelCofork.ofπ
      (integerRationalChainMap (TopCat.toSSet.obj P.fst) ≫
        rationalRestrictionChainFunctor.map (P.singularChainComplexπ rationalCoefficient))
      (integerRationalAmbient_relative_zero P))

@[reassoc] theorem integerRationalRelativeChainMap_π (P : TopPair.{u}) :
    P.singularChainComplexπ integerCoefficient ≫ integerRationalRelativeChainMap P=
      integerRationalChainMap (TopCat.toSSet.obj P.fst) ≫
        rationalRestrictionChainFunctor.map (P.singularChainComplexπ rationalCoefficient) :=
  Cofork.IsColimit.π_desc (P.isColimitCokernelCoforkSingularChainComplex integerCoefficient)

@[reassoc] theorem integerRationalRelativeChainMap_naturality
    {P Q : TopPair.{u}} (f : P ⟶ Q) :
    TopPair.singularChainComplexMap f integerCoefficient ≫ integerRationalRelativeChainMap Q=
      integerRationalRelativeChainMap P ≫ rationalRestrictionChainFunctor.map
        (TopPair.singularChainComplexMap f rationalCoefficient) := by
  apply (cancel_epi (P.singularChainComplexπ integerCoefficient)).1
  let fZ:=SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst f)) integerCoefficient
  let fQ:=SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst f)) rationalCoefficient
  have hZ : fZ ≫ Q.singularChainComplexπ integerCoefficient=
      P.singularChainComplexπ integerCoefficient ≫ TopPair.singularChainComplexMap f integerCoefficient :=
    TopPair.singularChainComplexπ_pair_naturality f integerCoefficient
  have hQ : fQ ≫ Q.singularChainComplexπ rationalCoefficient=
      P.singularChainComplexπ rationalCoefficient ≫ TopPair.singularChainComplexMap f rationalCoefficient :=
    TopPair.singularChainComplexπ_pair_naturality f rationalCoefficient
  calc
    _ = (P.singularChainComplexπ integerCoefficient ≫
        TopPair.singularChainComplexMap f integerCoefficient) ≫ integerRationalRelativeChainMap Q :=
      (Category.assoc _ _ _).symm
    _ = (fZ ≫ Q.singularChainComplexπ integerCoefficient) ≫ integerRationalRelativeChainMap Q :=
      congrArg (fun g=>g ≫ integerRationalRelativeChainMap Q) hZ.symm
    _ = fZ ≫ (Q.singularChainComplexπ integerCoefficient ≫ integerRationalRelativeChainMap Q) :=
      Category.assoc _ _ _
    _ = fZ ≫ (integerRationalChainMap (TopCat.toSSet.obj Q.fst) ≫
        rationalRestrictionChainFunctor.map (Q.singularChainComplexπ rationalCoefficient)) :=
      congrArg (fun g=>fZ ≫ g) (integerRationalRelativeChainMap_π Q)
    _ = (fZ ≫ integerRationalChainMap (TopCat.toSSet.obj Q.fst)) ≫
        rationalRestrictionChainFunctor.map (Q.singularChainComplexπ rationalCoefficient) :=
      (Category.assoc _ _ _).symm
    _ = (integerRationalChainMap (TopCat.toSSet.obj P.fst) ≫
        rationalRestrictionChainFunctor.map fQ) ≫
        rationalRestrictionChainFunctor.map (Q.singularChainComplexπ rationalCoefficient) :=
      congrArg (fun g=>g ≫ rationalRestrictionChainFunctor.map
        (Q.singularChainComplexπ rationalCoefficient))
        (integerRationalChainMap_naturality (TopCat.toSSet.map (TopPair.Hom.fst f)))
    _ = integerRationalChainMap (TopCat.toSSet.obj P.fst) ≫
        rationalRestrictionChainFunctor.map (fQ ≫ Q.singularChainComplexπ rationalCoefficient) := by
      rw [Functor.map_comp,Category.assoc]
    _ = integerRationalChainMap (TopCat.toSSet.obj P.fst) ≫
        rationalRestrictionChainFunctor.map (P.singularChainComplexπ rationalCoefficient ≫
          TopPair.singularChainComplexMap f rationalCoefficient) :=
      congrArg (fun g=>integerRationalChainMap (TopCat.toSSet.obj P.fst) ≫
        rationalRestrictionChainFunctor.map g) hQ
    _ = (integerRationalChainMap (TopCat.toSSet.obj P.fst) ≫
        rationalRestrictionChainFunctor.map (P.singularChainComplexπ rationalCoefficient)) ≫
        rationalRestrictionChainFunctor.map (TopPair.singularChainComplexMap f rationalCoefficient) := by
      rw [Functor.map_comp,Category.assoc]
    _ = (P.singularChainComplexπ integerCoefficient ≫ integerRationalRelativeChainMap P) ≫
        rationalRestrictionChainFunctor.map (TopPair.singularChainComplexMap f rationalCoefficient) :=
      congrArg (fun g=>g ≫ rationalRestrictionChainFunctor.map
        (TopPair.singularChainComplexMap f rationalCoefficient)) (integerRationalRelativeChainMap_π P).symm
    _ = _ := Category.assoc _ _ _

def integerRationalRelativeHomologyMap (P : TopPair.{u}) (n : ℕ) :
    P.singularHomology integerCoefficient n ⟶
      rationalRestriction.obj (P.singularHomology rationalCoefficient n) :=
  HomologicalComplex.homologyMap (integerRationalRelativeChainMap P) n ≫
    (restrictionHomologyIso (P.singularChainComplex rationalCoefficient) n).hom

@[reassoc] theorem integerRationalRelativeHomologyMap_π (P : TopPair.{u}) (n : ℕ) :
    HomologicalComplex.homologyMap (P.singularChainComplexπ integerCoefficient) n ≫
        integerRationalRelativeHomologyMap P n=
      integerRationalHomologyMap (TopCat.toSSet.obj P.fst) n ≫
        rationalRestriction.map (HomologicalComplex.homologyMap
          (P.singularChainComplexπ rationalCoefficient) n) := by
  have h:=congrArg (fun g=>HomologicalComplex.homologyMap g n) (integerRationalRelativeChainMap_π P)
  simp only [HomologicalComplex.homologyMap_comp] at h
  unfold integerRationalRelativeHomologyMap integerRationalHomologyMap
  rw [←Category.assoc,h,Category.assoc,restrictionHomologyIso_naturality,Category.assoc]

@[reassoc] theorem integerRationalRelativeHomologyMap_naturality
    {P Q : TopPair.{u}} (f : P ⟶ Q) (n : ℕ) :
    TopPair.singularHomologyMap f integerCoefficient n ≫ integerRationalRelativeHomologyMap Q n=
      integerRationalRelativeHomologyMap P n ≫
        rationalRestriction.map (TopPair.singularHomologyMap f rationalCoefficient n) := by
  have h:=congrArg (fun g=>HomologicalComplex.homologyMap g n) (integerRationalRelativeChainMap_naturality f)
  simp only [HomologicalComplex.homologyMap_comp] at h
  unfold integerRationalRelativeHomologyMap
  rw [←Category.assoc,h,Category.assoc,restrictionHomologyIso_naturality,Category.assoc]

#print axioms integerRationalRelativeChainMap
#print axioms integerRationalRelativeHomologyMap_π
#print axioms integerRationalRelativeHomologyMap_naturality
end KnotHolonomy.ContractRevision20261109.SourceIntegerRationalRelativeChain001
