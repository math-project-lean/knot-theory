import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD06

/-! The original integer/rational/physical-complex scalar maps, specialized
to the very same admissible-to-ordinary Filled/B pair map used by AD06. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P022OriginalScalar
open SC20Actual
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Geometry.SurfaceHomology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The original integral comparison and original coefficient cast commute
with precisely the original rational relative comparison. -/
theorem admissible_integer_rational_square :
    SSetPair.chainComplexMap (filledSmoothBoundaryInclusion x d n hn) integerCoefficient ≫
      admissiblePairCast (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)) =
    admissiblePairCast (filledSmoothBoundaryPair x d n hn) ≫
      DG01.RationalCap.asIntegerComplex.map (AD06.relativeMap x d n hn) :=
  admissiblePairCast_natural (filledSmoothBoundaryInclusion x d n hn)

/-- The original PD12 scalar square on every admissible relative integer
chain, with the literal physical complex coefficient on its lower edge. -/
theorem admissible_integer_physical_square (q : ℕ)
    (z : ((filledSmoothBoundaryPair x d n hn).chainComplex integerCoefficient).X q) :
    integerChainToPhysicalComplex (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)) q
      ((SSetPair.chainComplexMap (filledSmoothBoundaryInclusion x d n hn)
        integerCoefficient).f q |>.hom z) =
    ((SSetPair.chainComplexMap (filledSmoothBoundaryInclusion x d n hn)
      CurrentCoefficients.ccCoeff).f q).hom
        (integerChainToPhysicalComplex (filledSmoothBoundaryPair x d n hn) q z) :=
  integerChainToPhysicalComplex_natural (filledSmoothBoundaryInclusion x d n hn) q z

/-- This is the original SC20 scalar-extension comparison, on the exact map
whose quasi-isomorphism was proved by whole AD06. -/
theorem rational_physical_square :
    CurrentCoefficients.complexifyChain.map (AD06.relativeMap x d n hn) ≫
      (SC20.actual.carrier x d n hn).relativeComplex.hom =
    (SC20.actual.carrier x d n hn).smoothRelativeComplex.hom ≫
      SSetPair.chainComplexMap (filledSmoothBoundaryInclusion x d n hn)
        CurrentCoefficients.ccCoeff :=
  SC20.actual.complexNatural x d n hn

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P022OriginalScalar
