import SC20946RetainedComparison
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory DifferentialGeometry.Topology
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20946
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SC20Actual CurrentCoefficients
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Geometry.SurfaceHomology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local notation "F" => Filled x d n
local notation "P" => TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)
/-- The actual quotient cast consumes the literal retained originalQChain on
an arbitrary original integral chain of this same filled cap. -/
theorem retained_relative_coefficient (k : ℕ) (z : (integralSingularChains F).X k) :
    ((admissiblePairCast P).f k).hom ((((P).chainComplexπ integerCoefficient).f k).hom z) =
      (((P).chainComplexπ rationalCoefficient).f k).hom (originalQChain k z) := by
  have e := ConcreteCategory.congr_hom
    (congrArg (fun f => HomologicalComplex.Hom.f f k) (admissiblePairCast_π P)) z
  change ((admissiblePairCast P).f k).hom ((((P).chainComplexπ integerCoefficient).f k).hom z) =
    (((P).chainComplexπ rationalCoefficient).f k).hom ((originalIntegerQDegree (X:=F) k).hom z) at e
  rw [originalQChain_eq_current]
  exact e
/-- Explicit PD12 input transport, not a claim of the full PD12 theorem. -/
theorem retained_integer_to_physical_complex (k : ℕ) (z : (integralSingularChains F).X k) :
    integerChainToPhysicalComplex P k ((((P).chainComplexπ integerCoefficient).f k).hom z) =
      ((tensorPairChainIso P).hom.f k).hom
        ((1:ℂ) ⊗ₜ[ℚ] ((((P).chainComplexπ rationalCoefficient).f k).hom (originalQChain k z))) := by
  unfold integerChainToPhysicalComplex
  rw [retained_relative_coefficient x d n hn k z]
#print axioms retained_relative_coefficient
#print axioms retained_integer_to_physical_complex
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20946
