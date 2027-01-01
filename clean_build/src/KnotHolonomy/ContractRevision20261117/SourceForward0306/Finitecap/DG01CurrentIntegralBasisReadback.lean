import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01OriginalExcisedMixedValue
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory DifferentialGeometry.Topology KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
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
          simp only [RingHom.id_apply,zero_smul,map_zero]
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
    ((qPush (TopCat.ofHom f)).f k).hom (unitQ k σ) = unitQ k (integralSingularSimplexMap k f σ) := by
  exact ConcreteCategory.congr_hom (qPush_generator (TopCat.ofHom f) k σ) (ULift.up (1:ℚ))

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
#print axioms fromIntegerBasis_unique
#print axioms fromIntegerBasis_natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
