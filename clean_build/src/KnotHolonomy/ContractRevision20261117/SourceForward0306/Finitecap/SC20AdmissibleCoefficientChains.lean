import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20LiteralIntegerCoefficient
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01NativeIntegerRestrictionHomology
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20Actual
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass KnotHolonomy.Geometry.SurfaceHomology
open DG01.RationalCap
def admissibleIntegerRationalDegree (X : SSet.{0}) (n : ℕ) :
    (X.chainComplex integerCoefficient.{0}).X n ⟶
      asIntegerModule.obj ((X.chainComplex rationalCoefficient.{0}).X n) :=
  Sigma.desc (fun σ=>originalIntegerCoeffInclusion ≫ asIntegerModule.map (X.ιChainComplex σ))

@[reassoc (attr:=simp)] theorem ι_admissibleIntegerRationalDegree (X : SSet.{0}) {n : ℕ}
    (σ : X _⦋n⦌) :
    X.ιChainComplex σ ≫ admissibleIntegerRationalDegree X n=
      originalIntegerCoeffInclusion ≫ asIntegerModule.map (X.ιChainComplex σ) := by
  simp [admissibleIntegerRationalDegree,SSet.ιChainComplex]

theorem admissibleIntegerRationalDegree_boundary (X : SSet.{0}) (n : ℕ) :
    admissibleIntegerRationalDegree X (n+1) ≫
      asIntegerModule.map ((X.chainComplex rationalCoefficient).d (n+1) n)=
      (X.chainComplex integerCoefficient).d (n+1) n ≫ admissibleIntegerRationalDegree X n := by
  apply X.chainComplex_hom_ext
  intro σ
  rw [←Category.assoc,ι_admissibleIntegerRationalDegree,Category.assoc,←asIntegerModule.map_comp,
    SSet.ιChainComplex_d,Functor.map_sum]
  rw [←Category.assoc,SSet.ιChainComplex_d]
  simp only [Functor.map_zsmul,Preadditive.comp_sum,Preadditive.sum_comp,
    Preadditive.comp_zsmul,Preadditive.zsmul_comp,ι_admissibleIntegerRationalDegree]

def admissibleIntegerRationalChainMap (X : SSet.{0}) :
    X.chainComplex integerCoefficient.{0} ⟶ asIntegerComplex.obj (X.chainComplex rationalCoefficient.{0}) where
  f:=admissibleIntegerRationalDegree X
  comm' i j hij:=by
    change j+1=i at hij
    subst i
    exact admissibleIntegerRationalDegree_boundary X j

theorem admissibleIntegerRationalChainMap_naturality {X Y : SSet.{0}} (f : X ⟶ Y) :
    SSet.chainComplexMap f integerCoefficient ≫ admissibleIntegerRationalChainMap Y=
      admissibleIntegerRationalChainMap X ≫
        (asIntegerModule.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (SSet.chainComplexMap f rationalCoefficient) := by
  ext n : 1
  apply X.chainComplex_hom_ext
  intro σ
  change X.ιChainComplex σ ≫ (SSet.chainComplexMap f integerCoefficient).f n ≫
      admissibleIntegerRationalDegree Y n=
    X.ιChainComplex σ ≫ admissibleIntegerRationalDegree X n ≫
      asIntegerModule.map ((SSet.chainComplexMap f rationalCoefficient).f n)
  rw [←Category.assoc,SSet.ι_chainComplexMap_f,ι_admissibleIntegerRationalDegree,
    ←Category.assoc,ι_admissibleIntegerRationalDegree,Category.assoc,←asIntegerModule.map_comp,
    SSet.ι_chainComplexMap_f]

theorem admissibleCast_onSingular {Y : Type} [TopologicalSpace Y] (k : ℕ) :
    admissibleIntegerRationalDegree (TopCat.toSSet.obj (TopCat.of Y)) k = originalIntegerQDegree (X:=Y) k := rfl
#print axioms admissibleIntegerRationalChainMap
#print axioms admissibleIntegerRationalChainMap_naturality
#print axioms admissibleCast_onSingular
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20Actual
