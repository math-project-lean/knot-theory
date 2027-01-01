import SC20946ActualPD12Readback
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory DifferentialGeometry.Topology
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open KnotHolonomy.Geometry.SurfaceHomology
open SC20Actual CurrentCoefficients
/-- Fixed Type0, unnormalized original singular/admissible carriers. Every
carrier is pinned to the actual filled cap; no comparison or PD hypothesis. -/
structure SC20Data where
  carrier : ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n),
    SC20CurrentData x d n hn
  actualCarrier : ∀ x d n hn, carrier x d n hn = actualSC20Current x d n hn
  originalCoefficient : ∀ x d n hn k,
    originalQChain (X:=Filled x d n) k =
      ((carrier x d n hn).coefficientDegree k).hom.toAddMonoidHom
  smoothQuotient : ∀ x d n hn,
    SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).right rationalCoeff ≫
      (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff =
    (filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff ≫
      (carrier x d n hn).relativeComparison
  complexNatural : ∀ x d n hn,
    complexifyChain.map (carrier x d n hn).relativeComparison ≫
      (carrier x d n hn).relativeComplex.hom =
    (carrier x d n hn).smoothRelativeComplex.hom ≫
      SSetPair.chainComplexMap (filledSmoothBoundaryInclusion x d n hn) ccCoeff
  originalPD12 : ∀ x d n hn k (z : (integralSingularChains (Filled x d n)).X k),
    integerChainToPhysicalComplex (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)) k
      (((TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ integerCoefficient).f k |>.hom z) =
    (((carrier x d n hn).relativeComplex.hom.f k).hom)
      ((1:ℂ) ⊗ₜ[ℚ] (((TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoefficient).f k |>.hom (originalQChain k z)))
namespace SC20
/-- Literal constructor on the fixed original cap and coefficient spine. -/
def actual : SC20Data where
  carrier := actualSC20Current
  actualCarrier := by intros; rfl
  originalCoefficient := SC20946.originalQChain_same_filled_packet
  smoothQuotient := by
    intros
    exact SSetPair.chainComplexπ_naturality rationalCoeff _
  complexNatural := actualSC20Current_scalar_natural
  originalPD12 := SC20946.retained_integer_to_physical_complex
end SC20
end KnotHolonomy.ContractRevision20261117.SourceForward0306
