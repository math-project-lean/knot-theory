import SC20951SC21Consumer
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20951
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open SC20Actual CurrentCoefficients
variable (D : SC20Data) (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
theorem original_rational : (D.carrier x d n hn).rational = chainComplexQ (Filled x d n) := by
  rw [D.actualCarrier]; rfl
theorem original_integral : (D.carrier x d n hn).integral = integralSingularChains (Filled x d n) := by
  rw [D.actualCarrier]; rfl
theorem original_relative_cohomology (k : ℕ) :
    (D.carrier x d n hn).relativeCohomology k =
    (filledBoundaryPair x d n hn).singularCohomology rationalCoeff ℚ complexCoeff k := by
  rw [D.actualCarrier]; rfl
theorem original_smooth : (D.carrier x d n hn).smooth = filledSmoothSingular x d n hn := by
  rw [D.actualCarrier]; rfl
theorem original_ordinary_extension : (D.carrier x d n hn).ordinaryComplex =
    actualTensorChainNatIso.app (TopCat.of (Filled x d n)) := by rw [D.actualCarrier]; rfl
theorem original_smooth_extension : (D.carrier x d n hn).smoothRelativeComplex =
    tensorPairChainIso (filledSmoothBoundaryPair x d n hn) := by rw [D.actualCarrier]; rfl
theorem original_Q_head (k : ℕ) : originalQChain (X:=Filled x d n) k =
    ((D.carrier x d n hn).coefficientDegree k).hom.toAddMonoidHom :=
  D.originalCoefficient x d n hn k
/-- The actual coefficient object is ULift Q, not a normalized replacement. -/
theorem original_ULift : rationalCoeff = ModuleCat.of ℚ (ULift.{0} ℚ) := rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20951
