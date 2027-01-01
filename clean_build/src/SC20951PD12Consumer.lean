import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory DifferentialGeometry.Topology
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20951
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC20Actual CurrentCoefficients
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
variable (D : SC20Data) (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
/-- Canonical packet's extension lands in the original physical H2 object,
using precisely the original homology tensor isomorphism. -/
theorem H2_original :
    (D.carrier x d n hn).H2complex =
      tensorSingularHomologyIso (TopCat.of (Filled x d n)) 2 := by
  rw [D.actualCarrier]; rfl
/-- PD12 receives the packet extension and actual smooth relative inclusion. -/
theorem PD12_admissible_scalar_square :
    complexifyChain.map (D.carrier x d n hn).relativeComparison ≫
      (D.carrier x d n hn).relativeComplex.hom =
    (D.carrier x d n hn).smoothRelativeComplex.hom ≫
      SSetPair.chainComplexMap (filledSmoothBoundaryInclusion x d n hn) ccCoeff :=
  D.complexNatural x d n hn
/-- The extension commutes with the actual boundary quotient, not just
an unspecified complex-chain identification. -/
theorem PD12_actual_quotient :
    complexifyChain.map ((TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff) ≫
      (D.carrier x d n hn).relativeComplex.hom =
    (tensorSSetActualNat.app (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).right).hom ≫
      (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ ccCoeff := by
  rw [D.actualCarrier]
  exact filledRelativeCoefficientExtension_quotient x d n hn
/-- Actual admissible relative integer chains, including degenerate chains,
feed the same physical extension before or after inclusion. -/
theorem PD12_admissible_integer (k : ℕ)
    (z : ((filledSmoothBoundaryPair x d n hn).chainComplex integerCoefficient).X k) :
    (((D.carrier x d n hn).relativeComplex.hom.f k).hom)
      ((1:ℂ) ⊗ₜ[ℚ] ((admissiblePairCast (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn))).f k).hom
        (((SSetPair.chainComplexMap (filledSmoothBoundaryInclusion x d n hn) integerCoefficient).f k).hom z)) =
      ((SSetPair.chainComplexMap (filledSmoothBoundaryInclusion x d n hn) ccCoeff).f k).hom
        (integerChainToPhysicalComplex (filledSmoothBoundaryPair x d n hn) k z) := by
  rw [D.actualCarrier]
  exact originalFilledAdmissibleIntegerComplex x d n hn k z
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20951
