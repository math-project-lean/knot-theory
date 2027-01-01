import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Integral
import KnotHolonomy.FullContracts20261013.ExceptionalPairing
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Category.ModuleCat.Abelian
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 1024
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01LiteralIntegralRationalAbsolute
abbrev coeff : ModuleCat.{0} ℚ := ModuleCat.of ℚ (ULift.{0} ℚ)
abbrev QF := (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff
abbrev awQChains (X : TopCat.{0}) := (TopCat.toSSet.obj X).chainComplex coeff
abbrev qPush {X Y : TopCat.{0}} (f : X ⟶ Y) := SSet.chainComplexMap (TopCat.toSSet.map f) coeff
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
def unitQ (k : ℕ) (σ : integralSingularSimplex k X) : (awQChains (TopCat.of X)).X k :=
  ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ : coeff ⟶ (awQChains (TopCat.of X)).X k).hom (ULift.up (1 : ℚ))

def fromIntegerBasis (k : ℕ) : Chain k X →+ (awQChains (TopCat.of X)).X k :=
  ((integralSingularChainBasis k X).constr ℕ (fun σ => unitQ k σ)).toAddMonoidHom

@[simp] theorem fromIntegerBasis_simplex (k : ℕ) (σ : integralSingularSimplex k X) :
    fromIntegerBasis k (integralSimplexChain k σ) = unitQ k σ := by
  simp only [fromIntegerBasis,LinearMap.toAddMonoidHom_coe,
    ←integralSingularChainBasis_apply,Module.Basis.constr_basis]

theorem integerBasis_ext {G : Type*} [AddCommGroup G] {k : ℕ} (f g : Chain k X →+ G)
    (h : ∀ σ, f (integralSimplexChain k σ) = g (integralSimplexChain k σ)) : f = g := by
  let lift (t : Chain k X →+ G) : ((integralSingularChains X).X k) →ₗ[ℤ] G :=
    { toFun := t
      map_add' := t.map_add
      map_smul' := fun z v => by
        induction z using Int.induction_on with
        | zero =>
          simp only [zero_smul,map_zero]
          exact (congrArg t (@Module.zero_smul ℤ _ _ _ ((integralSingularChains X).X k).isModule v)).trans t.map_zero
        | succ z iz => simp only [RingHom.id_apply,add_smul,one_smul,map_add,iz]
        | pred z iz => simp only [RingHom.id_apply,sub_smul,one_smul,map_sub,iz] }
  have he : lift f = lift g := by
    apply (integralSingularChainBasis k X).ext
    intro σ
    change f ((integralSingularChainBasis k X) σ) = g ((integralSingularChainBasis k X) σ)
    rw [integralSingularChainBasis_apply]; exact h σ
  ext c; exact LinearMap.congr_fun he c

theorem fromIntegerBasis_unique (k : ℕ) (j : Chain k X →+ (awQChains (TopCat.of X)).X k)
    (hj : ∀ σ, j (integralSimplexChain k σ) = unitQ k σ) : j = fromIntegerBasis k :=
  integerBasis_ext _ _ (fun σ => (hj σ).trans (fromIntegerBasis_simplex k σ).symm)

theorem unitQ_natural (f : C(X,Y)) (k : ℕ) (σ : integralSingularSimplex k X) :
    ((qPush (TopCat.ofHom f)).f k).hom (unitQ k σ) = unitQ k (integralSingularSimplexMap k f σ) :=
  ConcreteCategory.congr_hom
    (SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map (TopCat.ofHom f)) coeff σ)
    (ULift.up (1:ℚ))
theorem fromIntegerBasis_natural (f : C(X,Y)) (k : ℕ) (c : Chain k X) :
    ((qPush (TopCat.ofHom f)).f k).hom (fromIntegerBasis k c) =
    fromIntegerBasis k (((integralSingularChainMap f).f k).hom c) := by
  let lhs := (((qPush (TopCat.ofHom f)).f k).hom.toAddMonoidHom).comp (fromIntegerBasis k)
  let rhs := (fromIntegerBasis k).comp (((integralSingularChainMap f).f k).hom.toAddMonoidHom)
  have hh : lhs = rhs := integerBasis_ext _ _ (fun σ => by
    change ((qPush (TopCat.ofHom f)).f k).hom (fromIntegerBasis k (integralSimplexChain k σ)) =
       fromIntegerBasis k (((integralSingularChainMap f).f k).hom (integralSimplexChain k σ))
    rw [fromIntegerBasis_simplex,integralSimplexChain_map,fromIntegerBasis_simplex,unitQ_natural])
  exact DFunLike.congr_fun hh c
theorem unitQ_boundary (k : ℕ) (σ : integralSingularSimplex (k+1) X) :
    ((awQChains (TopCat.of X)).d (k+1) k).hom (unitQ (k+1) σ) =
      ∑ i : Fin (k+2), ((-1 : ℤ)^i.val) • unitQ k (((TopCat.toSSet.obj (TopCat.of X)).δ i) σ) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  have h := S.ιChainComplex_d (R := coeff) σ
  let ev : (coeff ⟶ (awQChains (TopCat.of X)).X k) →+ (awQChains (TopCat.of X)).X k :=
    { toFun := fun f => f.hom (ULift.up (1:ℚ)), map_zero' := rfl, map_add' := fun _ _ => rfl }
  calc
    _ = ev (S.ιChainComplex σ ≫ (S.chainComplex coeff).d (k+1) k) := rfl
    _ = ev (∑ i : Fin (k+2), ((-1:ℤ)^i.val) • S.ιChainComplex ((S.δ i) σ)) := congrArg ev h
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_zsmul]
      rfl

theorem fromIntegerBasis_boundary (k : ℕ) (c : Chain (k+1) X) :
    ((awQChains (TopCat.of X)).d (k+1) k).hom (fromIntegerBasis (k+1) c) =
      fromIntegerBasis k (((integralSingularChains X).d (k+1) k).hom c) := by
  let lhs := (((awQChains (TopCat.of X)).d (k+1) k).hom.toAddMonoidHom).comp (fromIntegerBasis (k+1))
  let rhs := (fromIntegerBasis k).comp (((integralSingularChains X).d (k+1) k).hom.toAddMonoidHom)
  have he : lhs = rhs := integerBasis_ext _ _ (fun σ => by
    change ((awQChains _).d (k+1) k).hom (fromIntegerBasis (k+1) (integralSimplexChain _ σ)) =
      fromIntegerBasis k (((integralSingularChains X).d _ _).hom (integralSimplexChain _ σ))
    rw [fromIntegerBasis_simplex,unitQ_boundary,integralSimplexChain_boundary,map_sum]
    apply Finset.sum_congr rfl; intro i hi; rw [map_zsmul,fromIntegerBasis_simplex])
  exact DFunLike.congr_fun he c

/-- Underlying additive group with its canonical ℤ module, no adjunction or
preservation of homology is assumed. -/
def asIntegerModule : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℤ where
  obj V := ModuleCat.of ℤ V
  map f := ModuleCat.ofHom f.hom.toAddMonoidHom.toIntLinearMap
  map_id V := by ext v;rfl
  map_comp f g := by ext v;rfl
instance : asIntegerModule.PreservesZeroMorphisms where
  map_zero _ _ := by ext v;rfl
abbrev asIntegerComplex := asIntegerModule.mapHomologicalComplex (ComplexShape.down ℕ)
def basisCoefficientDegree (k : ℕ) :
    (integralSingularChains X).X k ⟶ asIntegerModule.obj ((awQChains (TopCat.of X)).X k) :=
  ModuleCat.ofHom ((integralSingularChainBasis k X).constr ℕ (fun σ => unitQ k σ))
def basisCoefficientChain (X : Type) [TopologicalSpace X] :
    integralSingularChains X ⟶ asIntegerComplex.obj (awQChains (TopCat.of X)) where
  f := basisCoefficientDegree
  comm' i j hij := by
    change j+1=i at hij
    subst i
    ext c
    exact fromIntegerBasis_boundary j c

theorem basisCoefficientChain_natural (f : C(X,Y)) :
    integralSingularChainMap f ≫ basisCoefficientChain Y =
      basisCoefficientChain X ≫ asIntegerComplex.map (qPush (TopCat.ofHom f)) := by
  ext k c
  exact (fromIntegerBasis_natural f k c).symm
theorem basisCoefficientChain_generators (k : ℕ) (σ : integralSingularSimplex k X) :
    ((basisCoefficientChain X).f k).hom (integralSimplexChain k σ) = unitQ k σ :=
  fromIntegerBasis_simplex k σ
instance : asIntegerModule.Additive where
  map_add := by intro X Y f g; ext x; rfl
/-- This assertion concerns forgetting only the rational action on a rational
complex: it is not exactness of arbitrary change of rings over ℤ. -/
theorem asInteger_shortExact (S : ShortComplex (ModuleCat.{0} ℚ)) (hS : S.ShortExact) :
    (S.map asIntegerModule).ShortExact := by
  let : Projective S.X₃ := ModuleCat.projective_of_free (Module.Basis.ofVectorSpace ℚ S.X₃)
  exact (hS.splittingOfProjective.map asIntegerModule).shortExact
instance : asIntegerModule.PreservesHomology :=
  ((Functor.exact_tfae asIntegerModule).out 1 3).mp asInteger_shortExact
abbrev integerHomology (n : ℕ) :=
  HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n
abbrev rationalHomology (n : ℕ) :=
  HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n
def asIntegerHomologyNat (n : ℕ) : asIntegerComplex ⋙ integerHomology n ≅ rationalHomology n ⋙ asIntegerModule :=
  let SQ := HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n
  let SZ := HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n
  let IQ := HomologicalComplex.homologyFunctorIso (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n
  let IZ := HomologicalComplex.homologyFunctorIso (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n
  let e : asIntegerComplex ⋙ SZ = SQ ⋙ asIntegerModule.mapShortComplex := rfl
  Functor.isoWhiskerLeft asIntegerComplex IZ ≪≫
    Functor.isoWhiskerRight (eqToIso e) (ShortComplex.homologyFunctor (ModuleCat.{0} ℤ)) ≪≫
    Functor.isoWhiskerLeft SQ (ShortComplex.homologyFunctorIso asIntegerModule) ≪≫
    Functor.isoWhiskerRight IQ.symm asIntegerModule
abbrev AbsoluteH (X : Type) [TopologicalSpace X] (k : ℕ) :=
  (QF.obj (TopCat.toSSet.obj (TopCat.of X))).homology k

/-- Literal coefficient map to the exact historical native rational absolute H. -/
def integerToRationalAbsoluteH (X : Type) [TopologicalSpace X] (k : ℕ) :
    integralSingularHomology k X ⟶ asIntegerModule.obj (AbsoluteH X k) :=
  HomologicalComplex.homologyMap (basisCoefficientChain X) k ≫
    ((asIntegerHomologyNat k).app (awQChains (TopCat.of X))).hom

#print axioms basisCoefficientChain_generators
#print axioms basisCoefficientChain_natural
#print axioms asIntegerHomologyNat
#print axioms integerToRationalAbsoluteH
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01LiteralIntegralRationalAbsolute
