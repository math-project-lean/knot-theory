import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20IntegralAdmissibleQuotient
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20CurrentPacketTraceConsumer
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentRelativeNormalizationUnique
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory DifferentialGeometry.Topology
open scoped Simplicial TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20Actual
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01.RationalCap CurrentCoefficients
/-- Literal scalar extension on any admissible *relative Z-chain*; it first
descends the integer coefficient map to the quotient. -/
def integerChainToPhysicalComplex (P : SSetPair.{0}) (k : ℕ) (z : (P.chainComplex integerCoefficient).X k) :
    (P.chainComplex ccCoeff).X k :=
  ((tensorPairChainIso P).hom.f k).hom ((1:ℂ) ⊗ₜ[ℚ] ((admissiblePairCast P).f k).hom z)
theorem integerChainToPhysicalComplex_natural {P T : SSetPair.{0}} (f : P ⟶ T) (k : ℕ)
    (z : (P.chainComplex integerCoefficient).X k) :
    integerChainToPhysicalComplex T k (((SSetPair.chainComplexMap f integerCoefficient).f k).hom z) =
      ((SSetPair.chainComplexMap f ccCoeff).f k).hom (integerChainToPhysicalComplex P k z) := by
  let c : (P.chainComplex rationalCoefficient).X k := ((admissiblePairCast P).f k).hom z
  have rz := ConcreteCategory.congr_hom (congrArg (fun g => HomologicalComplex.Hom.f g k) (admissiblePairCast_natural f)) z
  change ((admissiblePairCast T).f k).hom (((SSetPair.chainComplexMap f integerCoefficient).f k).hom z) =
      ((SSetPair.chainComplexMap f rationalCoefficient).f k).hom c at rz
  have q := ConcreteCategory.congr_hom (congrArg (fun g => HomologicalComplex.Hom.f g k) (tensorPairChainIso_natural f)) ((1:ℂ) ⊗ₜ[ℚ] c)
  change ((tensorPairChainIso T).hom.f k).hom ((complexify.map ((SSetPair.chainComplexMap f rationalCoefficient).f k)).hom ((1:ℂ) ⊗ₜ[ℚ] c)) = _ at q
  rw [complexify_map_tmul] at q
  unfold integerChainToPhysicalComplex
  rw [rz]
  exact q
theorem originalFilledAdmissibleIntegerComplex (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (k : ℕ) (z : ((filledSmoothBoundaryPair x d n hn).chainComplex integerCoefficient).X k) :
    integerChainToPhysicalComplex (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)) k
      (((SSetPair.chainComplexMap (filledSmoothBoundaryInclusion x d n hn) integerCoefficient).f k).hom z) =
      ((SSetPair.chainComplexMap (filledSmoothBoundaryInclusion x d n hn) ccCoeff).f k).hom
        (integerChainToPhysicalComplex (filledSmoothBoundaryPair x d n hn) k z) :=
  integerChainToPhysicalComplex_natural _ k z
#print axioms integerChainToPhysicalComplex_natural
#print axioms originalFilledAdmissibleIntegerComplex
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20Actual
