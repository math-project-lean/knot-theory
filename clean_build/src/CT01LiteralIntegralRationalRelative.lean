import CT01LiteralIntegralRationalAbsolute
import TauCeti.AlgebraicTopology.Singular.Relative
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 1024
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01LiteralIntegralRationalAbsolute
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
abbrev qSubsetPair (A : Set X) := TopPair.toSSetPair.obj (TopPair.ofSubset (X := TopCat.of X) A)
abbrev qSubsetπ (A : Set X) := (qSubsetPair A).chainComplexπ coeff

theorem basisCoefficient_relative_zero (A : Set X) :
    integralSingularChainMap (singularSubspaceInclusion A) ≫ basisCoefficientChain X ≫
      asIntegerComplex.map (qSubsetπ A) = 0 := by
  rw [←Category.assoc,basisCoefficientChain_natural,Category.assoc,←Functor.map_comp]
  have h : qPush (TopCat.ofHom (singularSubspaceInclusion A)) ≫ qSubsetπ A = 0 :=
    ((qSubsetPair A).cokernelCoforkChainComplex coeff).condition
  rw [h,Functor.map_zero,comp_zero]
def rationalizeRelative (A : Set X) : integralRelativeChains A ⟶
    asIntegerComplex.obj ((qSubsetPair A).chainComplex coeff) :=
  cokernel.desc _ _ (basisCoefficient_relative_zero A)

theorem rationalizeRelative_proj (A : Set X) :
    (integralRelativeChainSequence A).g ≫ rationalizeRelative A =
        basisCoefficientChain X ≫ asIntegerComplex.map (qSubsetπ A) :=
  cokernel.π_desc _ _ _

theorem rationalizeRelative_proj_simplex (A : Set X) (k : ℕ) (σ : integralSingularSimplex k X) :
    ((rationalizeRelative A).f k).hom (((integralRelativeChainSequence A).g.f k).hom (integralSimplexChain k σ)) =
      ((qSubsetπ A).f k).hom (unitQ k σ) := by
  have h := congrArg (fun f : integralSingularChains X ⟶ asIntegerComplex.obj ((qSubsetPair A).chainComplex coeff) => (f.f k).hom (integralSimplexChain k σ)) (rationalizeRelative_proj A)
  exact h.trans (congrArg ((qSubsetπ A).f k).hom (basisCoefficientChain_generators k σ))
abbrev subsetMap (f : C(X,Y)) {A : Set X} {B : Set Y} (h : Set.MapsTo f A B) :=
  TopPair.ofSubsetMap (TopCat.ofHom f) h
abbrev qSubsetMap (f : C(X,Y)) {A : Set X} {B : Set Y} (h : Set.MapsTo f A B) :=
  SSetPair.chainComplexMap (TopPair.toSSetPair.map (subsetMap f h)) coeff

theorem original_integral_π_nat (f : C(X,Y)) {A : Set X} {B : Set Y} (h : Set.MapsTo f A B) :
    (integralRelativeChainSequence A).g ≫ integralRelativeChainMap f h =
       integralSingularChainMap f ≫ (integralRelativeChainSequence B).g := by
  simp [integralRelativeChainSequence,integralRelativeChainMap,cokernel.map]

theorem original_rational_π_nat (f : C(X,Y)) {A : Set X} {B : Set Y} (h : Set.MapsTo f A B) :
    qSubsetπ A ≫ qSubsetMap f h = qPush (TopCat.ofHom f) ≫ qSubsetπ B :=
  (((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℚ)).app coeff).naturality
     (TopPair.toSSetPair.map (subsetMap f h))).symm

theorem rationalizeRelative_natural (f : C(X,Y)) {A : Set X} {B : Set Y} (h : Set.MapsTo f A B) :
    integralRelativeChainMap f h ≫ rationalizeRelative B =
      rationalizeRelative A ≫ asIntegerComplex.map (qSubsetMap f h) := by
  apply (cancel_epi (cokernel.π (integralSingularChainMap (singularSubspaceInclusion A)))).mp
  change (integralRelativeChainSequence A).g ≫ _ = (integralRelativeChainSequence A).g ≫ _
  rw [←Category.assoc,original_integral_π_nat,Category.assoc,rationalizeRelative_proj,
    ←Category.assoc,basisCoefficientChain_natural,Category.assoc,←Functor.map_comp,
    ←original_rational_π_nat,Functor.map_comp,←Category.assoc (integralRelativeChainSequence A).g,
    rationalizeRelative_proj,Category.assoc]

def integerToRationalRelativeH (A : Set X) (k : ℕ) :
    integralRelativeHomology k A ⟶ asIntegerModule.obj (((qSubsetPair A).chainComplex coeff).homology k) :=
  HomologicalComplex.homologyMap (rationalizeRelative A) k ≫
    ((asIntegerHomologyNat k).app ((qSubsetPair A).chainComplex coeff)).hom

theorem integerToRationalRelativeH_natural (f : C(X,Y)) {A : Set X} {B : Set Y} (h : Set.MapsTo f A B) (k : ℕ) :
    HomologicalComplex.homologyMap (integralRelativeChainMap f h) k ≫ integerToRationalRelativeH B k =
      integerToRationalRelativeH A k ≫ asIntegerModule.map (HomologicalComplex.homologyMap (qSubsetMap f h) k) := by
  let H := integerHomology k
  have hn := congrArg H.map (rationalizeRelative_natural f h)
  simp only [Functor.map_comp] at hn
  change H.map _ ≫ H.map _ ≫ _ = (H.map _ ≫ _) ≫ _
  rw [←Category.assoc,hn,Category.assoc,Category.assoc]
  exact congrArg (fun t => H.map (rationalizeRelative A) ≫ t) ((asIntegerHomologyNat k).hom.naturality (qSubsetMap f h))
#print axioms rationalizeRelative_proj_simplex
#print axioms rationalizeRelative_natural
#print axioms integerToRationalRelativeH_natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01LiteralIntegralRationalAbsolute
