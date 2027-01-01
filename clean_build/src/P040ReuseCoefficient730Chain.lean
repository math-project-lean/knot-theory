import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import KnotHolonomy.Handoff20261011.IntegralSingularLoopClass

/-! The literal finite singular-chain coefficient map Z -> Q. Restriction
of scalars is used only to express its additive target in the same category.
No rationalization/flatness isomorphism or new homology hypothesis is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option maxRecDepth 1024
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Gauss730Coefficient
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Geometry.SurfaceHomology
universe u

abbrev rationalRestriction : ModuleCat.{u} ℚ ⥤ ModuleCat.{u} ℤ :=
  ModuleCat.restrictScalars (Int.castRingHom ℚ)

instance rationalRestriction_preservesHomology : rationalRestriction.{u}.PreservesHomology := by
  infer_instance

def coefficientInclusion : integerCoefficient.{u} ⟶ rationalRestriction.obj rationalCoefficient.{u} :=
  ModuleCat.ofHom (X:=integerCoefficient.{u}) (Y:=rationalRestriction.obj rationalCoefficient.{u})
    { toFun:=fun z=>ULift.up (z.down : ℚ)
      map_add':=by
        intro z w
        apply ULift.ext
        change ((z.down+w.down:ℤ):ℚ)=(z.down:ℚ)+(w.down:ℚ)
        simp
      map_smul':=by
        intro n z
        apply ULift.ext
        change ((n*z.down:ℤ):ℚ)=(n:ℚ)*(z.down:ℚ)
        simp }

@[simp] theorem coefficientInclusion_one :
    coefficientInclusion (ULift.up (1:ℤ))=ULift.up (1:ℚ) := by
  change ULift.up ((1:ℤ):ℚ)=ULift.up (1:ℚ)
  simp

abbrev restrictedRationalChain (X : SSet.{u}) : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (rationalRestriction.mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (X.chainComplex rationalCoefficient.{u})

def integerRationalDegree (X : SSet.{u}) (n : ℕ) :
    (X.chainComplex integerCoefficient.{u}).X n ⟶
      rationalRestriction.obj ((X.chainComplex rationalCoefficient.{u}).X n) :=
  Sigma.desc (fun σ=>coefficientInclusion ≫ rationalRestriction.map (X.ιChainComplex σ))

@[reassoc (attr:=simp)] theorem ι_integerRationalDegree (X : SSet.{u}) {n : ℕ}
    (σ : X _⦋n⦌) :
    X.ιChainComplex σ ≫ integerRationalDegree X n=
      coefficientInclusion ≫ rationalRestriction.map (X.ιChainComplex σ) := by
  simp [integerRationalDegree,SSet.ιChainComplex]

theorem integerRationalDegree_boundary (X : SSet.{u}) (n : ℕ) :
    integerRationalDegree X (n+1) ≫
      rationalRestriction.map ((X.chainComplex rationalCoefficient).d (n+1) n)=
      (X.chainComplex integerCoefficient).d (n+1) n ≫ integerRationalDegree X n := by
  apply X.chainComplex_hom_ext
  intro σ
  rw [←Category.assoc,ι_integerRationalDegree,Category.assoc,←rationalRestriction.map_comp,
    SSet.ιChainComplex_d,Functor.map_sum]
  rw [←Category.assoc,SSet.ιChainComplex_d]
  simp only [Functor.map_zsmul,Preadditive.comp_sum,Preadditive.sum_comp,
    Preadditive.comp_zsmul,Preadditive.zsmul_comp,ι_integerRationalDegree]

def integerRationalChainMap (X : SSet.{u}) :
    X.chainComplex integerCoefficient.{u} ⟶ restrictedRationalChain X where
  f:=integerRationalDegree X
  comm' i j hij:=by
    change j+1=i at hij
    subst i
    exact integerRationalDegree_boundary X j

@[simp] theorem integerRationalChainMap_f (X : SSet.{u}) (n : ℕ) :
    (integerRationalChainMap X).f n=integerRationalDegree X n := rfl

theorem integerRationalChainMap_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.chainComplexMap f integerCoefficient ≫ integerRationalChainMap Y=
      integerRationalChainMap X ≫
        (rationalRestriction.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (SSet.chainComplexMap f rationalCoefficient) := by
  ext n : 1
  apply X.chainComplex_hom_ext
  intro σ
  change X.ιChainComplex σ ≫ (SSet.chainComplexMap f integerCoefficient).f n ≫
      integerRationalDegree Y n=
    X.ιChainComplex σ ≫ integerRationalDegree X n ≫
      rationalRestriction.map ((SSet.chainComplexMap f rationalCoefficient).f n)
  rw [←Category.assoc,SSet.ι_chainComplexMap_f,ι_integerRationalDegree,
    ←Category.assoc,ι_integerRationalDegree,Category.assoc,←rationalRestriction.map_comp,
    SSet.ι_chainComplexMap_f]

theorem integerRationalChainMap_simplex_one (X : SSet.{u}) {n : ℕ} (σ : X _⦋n⦌) :
    (integerRationalChainMap X).f n
      ((X.ιChainComplex (R:=integerCoefficient.{u}) σ) (ULift.up (1:ℤ)))=
      (X.ιChainComplex (R:=rationalCoefficient.{u}) σ) (ULift.up (1:ℚ)) := by
  have h:=ι_integerRationalDegree X σ
  exact congrArg (fun f:integerCoefficient.{u} ⟶
    rationalRestriction.obj ((X.chainComplex rationalCoefficient.{u}).X n)=>f (ULift.up 1)) h

#print axioms integerRationalChainMap
#print axioms integerRationalChainMap_naturality
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Gauss730Coefficient
