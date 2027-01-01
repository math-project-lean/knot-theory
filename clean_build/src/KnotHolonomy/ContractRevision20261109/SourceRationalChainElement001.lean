import KnotHolonomy.ContractRevision20261109.SourceRationalRelativeFour001
import Original946IntegerRationalChain

/-! Literal elements as coefficient maps, for the unchanged finite integral
chains after the actual coefficient inclusion. No homology class is selected. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicTopology
namespace KnotHolonomy.ContractRevision20261109.SourceRationalChainElement001
open KnotHolonomy.Geometry.SurfaceHomology
open SourceIntegerRationalChain001
universe u

def rationalElement {M:ModuleCat.{u} ℚ} (a:M) : rationalCoefficient.{u} ⟶ M :=
  ModuleCat.ofHom
    { toFun:=fun z=>z.down • a
      map_add':=by intro z w;exact add_smul _ _ _
      map_smul':=by intro r z;exact mul_smul _ _ _ }

theorem rationalElement_one {M:ModuleCat.{u} ℚ} (a:M) :
    rationalElement a (ULift.up (1:ℚ))=a := one_smul ℚ a

theorem rationalElement_comp {M N:ModuleCat.{u} ℚ} (a:M) (f:M⟶N) :
    rationalElement a ≫ f=rationalElement (f a) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact map_smul f.hom z.down a

theorem rationalElement_add {M:ModuleCat.{u} ℚ} (a b:M) :
    rationalElement (a+b)=rationalElement a+rationalElement b := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact smul_add _ _ _

theorem rationalElement_neg {M:ModuleCat.{u} ℚ} (a:M) :
    rationalElement (-a) = -rationalElement a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact smul_neg _ _

theorem rationalElement_zero {M:ModuleCat.{u} ℚ} :
    rationalElement (0:M)=0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact smul_zero _

def integralChainQ (X:TopCat.{u}) (n:ℕ)
    (a:((TopCat.toSSet.obj X).chainComplex
      KnotHolonomy.Handoff20261011.IntegralSingularLoopClass.integerCoefficient).X n) :
    rationalCoefficient.{u} ⟶ ((TopCat.toSSet.obj X).chainComplex rationalCoefficient).X n :=
  rationalElement ((integerRationalDegree (TopCat.toSSet.obj X) n) a)

theorem integralChainQ_boundary (X:TopCat.{u}) (n:ℕ)
    (a:((TopCat.toSSet.obj X).chainComplex
      KnotHolonomy.Handoff20261011.IntegralSingularLoopClass.integerCoefficient).X (n+1)) :
    integralChainQ X (n+1) a ≫
      ((TopCat.toSSet.obj X).chainComplex rationalCoefficient).d (n+1) n=
    integralChainQ X n
      (((TopCat.toSSet.obj X).chainComplex
        KnotHolonomy.Handoff20261011.IntegralSingularLoopClass.integerCoefficient).d (n+1) n a) := by
  rw [integralChainQ,rationalElement_comp]
  apply congrArg rationalElement
  exact congrArg (fun f=>f.hom a) (integerRationalDegree_boundary (TopCat.toSSet.obj X) n)

theorem integralChainQ_naturality {X Y:TopCat.{u}} (f:X⟶Y) (n:ℕ)
    (a:((TopCat.toSSet.obj X).chainComplex
      KnotHolonomy.Handoff20261011.IntegralSingularLoopClass.integerCoefficient).X n) :
    integralChainQ X n a ≫
      (SSet.chainComplexMap (TopCat.toSSet.map f) rationalCoefficient).f n=
    integralChainQ Y n
      ((SSet.chainComplexMap (TopCat.toSSet.map f)
        KnotHolonomy.Handoff20261011.IntegralSingularLoopClass.integerCoefficient).f n a) := by
  rw [integralChainQ,rationalElement_comp]
  apply congrArg rationalElement
  exact (congrArg (fun g=>g.f n a)
    (integerRationalChainMap_naturality (TopCat.toSSet.map f))).symm

#print axioms integralChainQ_boundary
#print axioms integralChainQ_naturality
end KnotHolonomy.ContractRevision20261109.SourceRationalChainElement001
