import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentTensorSimplex
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentComplexUnit
import Mathlib.AlgebraicTopology.SingularHomology.Basic

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology
open KnotHolonomy.Geometry.SurfaceHomology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients

abbrev rationalH (n : ℕ) :=
  (singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj rationalCoefficient.{0}

abbrev complexH (n : ℕ) :=
  (singularHomologyFunctor (ModuleCat.{0} ℂ) n).obj complexCoefficient

/-- The object expression of the retained H2CObject, with the literal
singular complex, the literal coefficient object, and the same topology. -/
abbrev currentH2CObject (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℂ :=
  (complexH 2).obj (TopCat.of X)

private def HQ (n : ℕ) := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n
private def HC (n : ℕ) := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.down ℕ) n

def tensorHomologyNat (n : ℕ) : complexifyChain ⋙ HC n ≅ HQ n ⋙ complexify :=
  NatIso.ofComponents (fun K => (K.sc n).mapHomologyIso complexify) (by
    intro K L f
    exact ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n).map f)
      complexify)

def tensorSSetNat (R : ModuleCat.{0} ℚ) :
    (SSet.chainComplexFunctor (ModuleCat.{0} ℂ)).obj (complexify.obj R) ≅
      (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj R ⋙ complexifyChain :=
  NatIso.ofComponents (fun X => tensorSimplexChainIso X R)
    (fun f => tensorSimplexChainIso_natural f R)

def tensorSSetHomologyIso (X : SSet.{0}) (R : ModuleCat.{0} ℚ) (n : ℕ) :
    complexify.obj (X.homology R n) ≅ X.homology (complexify.obj R) n :=
  ((tensorHomologyNat n).app (X.chainComplex R)).symm ≪≫
    (HC n).mapIso (tensorSimplexChainIso X R).symm

theorem tensorSSetHomologyIso_natural {X Y : SSet.{0}} (f : X ⟶ Y)
    (R : ModuleCat.{0} ℚ) (n : ℕ) :
    complexify.map (SSet.homologyMap f R n) ≫ (tensorSSetHomologyIso Y R n).hom =
      (tensorSSetHomologyIso X R n).hom ≫ SSet.homologyMap f (complexify.obj R) n := by
  have hC := (tensorSSetNat R).inv.naturality f
  have hH := (tensorHomologyNat n).inv.naturality (SSet.chainComplexMap f R)
  let G := HC n
  have h := congrArg (fun k => G.map k) hC
  simp only [Functor.map_comp] at h
  change complexify.map (SSet.homologyMap f R n) ≫
      ((tensorHomologyNat n).app (Y.chainComplex R)).inv =
    ((tensorHomologyNat n).app (X.chainComplex R)).inv ≫ G.map (complexifyChain.map (SSet.chainComplexMap f R)) at hH
  change G.map (complexifyChain.map (SSet.chainComplexMap f R)) ≫ G.map (tensorSimplexChainIso Y R).inv =
    G.map (tensorSimplexChainIso X R).inv ≫ SSet.homologyMap f (complexify.obj R) n at h
  change complexify.map (SSet.homologyMap f R n) ≫
      ((tensorHomologyNat n).app (Y.chainComplex R)).inv ≫ G.map (tensorSimplexChainIso Y R).inv =
    (((tensorHomologyNat n).app (X.chainComplex R)).inv ≫
      G.map (tensorSimplexChainIso X R).inv) ≫ SSet.homologyMap f (complexify.obj R) n
  rw [←Category.assoc,hH,Category.assoc,h,Category.assoc]

private def singularUnits (n : ℕ) :
    (singularHomologyFunctor (ModuleCat.{0} ℂ) n).obj (complexify.obj rationalCoefficient.{0}) ≅
      complexH n :=
  (singularHomologyFunctor (ModuleCat.{0} ℂ) n).mapIso complexUnitIso

/-- Canonical scalar extension to actual ordinary singular homology.
The tensor, simplex-chain, and coefficient-unit comparisons are all
constructed in the qualified current core. -/
def tensorSingularHomologyIso (X : TopCat.{0}) (n : ℕ) :
    complexify.obj ((rationalH n).obj X) ≅ (complexH n).obj X :=
  tensorSSetHomologyIso (TopCat.toSSet.obj X) rationalCoefficient n ≪≫ (singularUnits n).app X

theorem tensorSingularHomologyIso_natural {X Y : TopCat.{0}}
    (f : X ⟶ Y) (n : ℕ) :
    complexify.map ((rationalH n).map f) ≫ (tensorSingularHomologyIso Y n).hom =
      (tensorSingularHomologyIso X n).hom ≫ (complexH n).map f := by
  have h0 := tensorSSetHomologyIso_natural (TopCat.toSSet.map f) rationalCoefficient n
  have h1 := (singularUnits n).hom.naturality f
  change complexify.map ((rationalH n).map f) ≫ (tensorSingularHomologyIso Y n).hom =
    (tensorSingularHomologyIso X n).hom ≫ (complexH n).map f
  unfold tensorSingularHomologyIso
  simp only [Iso.trans_hom]
  rw [←Category.assoc]
  erw [h0]
  rw [Category.assoc]
  erw [h1]
  rw [Category.assoc]
  rfl

#print axioms tensorSingularHomologyIso
#print axioms tensorSingularHomologyIso_natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
