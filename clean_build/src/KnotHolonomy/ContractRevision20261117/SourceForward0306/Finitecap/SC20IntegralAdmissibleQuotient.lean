import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20AdmissibleCoefficientChains
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20ActualCoefficientCarrier
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20Actual
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass KnotHolonomy.Geometry.SurfaceHomology
open DG01.RationalCap
private theorem castBoundaryVanishing (P : SSetPair.{0}) :
    SSet.chainComplexMap P.hom integerCoefficient ≫ admissibleIntegerRationalChainMap P.right ≫
      asIntegerComplex.map (P.chainComplexπ rationalCoefficient) = 0 := by
  have nat : SSet.chainComplexMap P.hom integerCoefficient ≫ admissibleIntegerRationalChainMap P.right =
      admissibleIntegerRationalChainMap P.left ≫ asIntegerComplex.map (SSet.chainComplexMap P.hom rationalCoefficient) :=
    admissibleIntegerRationalChainMap_naturality (X:=P.left) (Y:=P.right) P.hom
  rw [←Category.assoc,nat,Category.assoc,←Functor.map_comp]
  simp
def admissiblePairCastWithRule (P : SSetPair.{0}) :=
  CokernelCofork.IsColimit.desc' (P.isColimitCokernelCoforkChainComplex integerCoefficient)
    (admissibleIntegerRationalChainMap P.right ≫ asIntegerComplex.map (P.chainComplexπ rationalCoefficient))
    (castBoundaryVanishing P)
def admissiblePairCast (P : SSetPair.{0}) : P.chainComplex integerCoefficient ⟶ asIntegerComplex.obj (P.chainComplex rationalCoefficient) :=
  (admissiblePairCastWithRule P).1
@[reassoc] theorem admissiblePairCast_π (P : SSetPair.{0}) :
    P.chainComplexπ integerCoefficient ≫ admissiblePairCast P =
      admissibleIntegerRationalChainMap P.right ≫ asIntegerComplex.map (P.chainComplexπ rationalCoefficient) :=
  (admissiblePairCastWithRule P).2
theorem admissiblePairCast_natural {P T : SSetPair.{0}} (f : P ⟶ T) :
    SSetPair.chainComplexMap f integerCoefficient ≫ admissiblePairCast T =
      admissiblePairCast P ≫ asIntegerComplex.map (SSetPair.chainComplexMap f rationalCoefficient) := by
  apply (cancel_epi (P.chainComplexπ integerCoefficient)).mp
  have hZ := ((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℤ)).app integerCoefficient).naturality f
  have hQ := ((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℚ)).app rationalCoefficient).naturality f
  change SSet.chainComplexMap f.right integerCoefficient ≫ T.chainComplexπ integerCoefficient =
      P.chainComplexπ integerCoefficient ≫ SSetPair.chainComplexMap f integerCoefficient at hZ
  change SSet.chainComplexMap f.right rationalCoefficient ≫ T.chainComplexπ rationalCoefficient =
      P.chainComplexπ rationalCoefficient ≫ SSetPair.chainComplexMap f rationalCoefficient at hQ
  rw [←Category.assoc,←hZ,Category.assoc,admissiblePairCast_π,←Category.assoc,
    admissibleIntegerRationalChainMap_naturality,Category.assoc,←Functor.map_comp,hQ,Functor.map_comp,
    ←Category.assoc,←admissiblePairCast_π,Category.assoc]
#print axioms admissiblePairCast_π
#print axioms admissiblePairCast_natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20Actual
