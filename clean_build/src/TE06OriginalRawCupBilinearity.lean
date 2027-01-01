import TE06OriginalRawCupAssociative

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

private theorem originalRatCochain_ext_units (X : TopCat.{0}) (r : ℕ)
    {a b : RationalFunctional X r}
    (h : ∀ s : originalSimplex X r, a (originalUnit X s) = b (originalUnit X s)) : a = b := by
  have h' : (ModuleCat.ofHom a : (chainComplexQ X).X r ⟶ ModuleCat.of ℚ ℚ) = ModuleCat.ofHom b :=
    shuffleOriginalChainHom_ext_units X r h
  exact congrArg (fun f : (chainComplexQ X).X r ⟶ ModuleCat.of ℚ ℚ => f.hom) h'

def originalRawCupAt_rightLinear (X : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a : RationalFunctional X c.1.1) : RationalFunctional X c.1.2 →ₗ[ℚ] RationalFunctional X r where
  toFun b := originalRawCupAt X r c a b
  map_add' b b' := by
    apply originalRatCochain_ext_units
    intro s
    simp only [LinearMap.add_apply, originalRawCupAt_generator, mul_add]
  map_smul' t b := by
    apply originalRatCochain_ext_units
    intro s
    simp only [LinearMap.smul_apply, originalRawCupAt_generator, RingHom.id_apply, smul_eq_mul]
    ring

def originalRawCupAt_leftLinear (X : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (b : RationalFunctional X c.1.2) : RationalFunctional X c.1.1 →ₗ[ℚ] RationalFunctional X r where
  toFun a := originalRawCupAt X r c a b
  map_add' a a' := by
    apply originalRatCochain_ext_units
    intro s
    simp only [LinearMap.add_apply, originalRawCupAt_generator, add_mul]
  map_smul' t a := by
    apply originalRatCochain_ext_units
    intro s
    simp only [LinearMap.smul_apply, originalRawCupAt_generator, RingHom.id_apply, smul_eq_mul]
    ring

theorem originalRawCupAt_sub_left (X : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a a' : RationalFunctional X c.1.1) (b : RationalFunctional X c.1.2) :
    originalRawCupAt X r c (a - a') b =
      originalRawCupAt X r c a b - originalRawCupAt X r c a' b :=
  map_sub (originalRawCupAt_leftLinear X r c b) a a'

theorem originalRawCupAt_sub_right (X : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a : RationalFunctional X c.1.1) (b b' : RationalFunctional X c.1.2) :
    originalRawCupAt X r c a (b - b') =
      originalRawCupAt X r c a b - originalRawCupAt X r c a b' :=
  map_sub (originalRawCupAt_rightLinear X r c a) b b'

theorem originalRawCupAt_zsmul_left (X : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional X c.1.2) (z : ℤ) :
    originalRawCupAt X r c (z • a) b = z • originalRawCupAt X r c a b :=
  map_zsmul (originalRawCupAt_leftLinear X r c b) z a

theorem originalRawCupAt_zsmul_right (X : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional X c.1.2) (z : ℤ) :
    originalRawCupAt X r c a (z • b) = z • originalRawCupAt X r c a b :=
  map_zsmul (originalRawCupAt_rightLinear X r c a) z b

#print axioms originalRawCupAt_leftLinear
#print axioms originalRawCupAt_rightLinear
#print axioms originalRawCupAt_sub_left
#print axioms originalRawCupAt_sub_right
#print axioms originalRawCupAt_zsmul_left
#print axioms originalRawCupAt_zsmul_right

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
