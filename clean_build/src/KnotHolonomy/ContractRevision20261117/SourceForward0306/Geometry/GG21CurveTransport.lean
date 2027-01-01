import KnotHolonomy.ContractRevision20261114.ActualSmoothScalarCurveFTC075
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhaseTransport
noncomputable section
set_option autoImplicit false
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21CurveTransport
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.ContractRevision20261114.ActualSmoothScalarCurveFTC075
open KnotHolonomy.ContractRevision20261114.ActualSmoothScalarPeriod075
open KnotHolonomy.ContractRevision20261031.ActualNormalMeridianScalarLimit
open GG21PhaseTransport GG21ScalarTransport
universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hAb : AbelianBoundary S) (side : Bool)

/-- Forward ODE along the ORIGINAL smooth exterior curve, using the actual
matrix-diagonal coefficient on its actual tangent, not an expected eta. -/
def originalCurveRootTransport
    (gamma : ℝ → Complement (ASDGeometry.endKnot (K := K) side))
    (t0 : ℝ) (c0 : ℂ) (t : ℝ) : ℂ :=
  rootScalarTransport (actualBoundaryCurveScalarIntegrand S side gamma) t0 c0 t

theorem originalCurveRootTransport_hasDerivAt
    (gamma : ℝ → Complement (ASDGeometry.endKnot (K := K) side))
    (hgamma : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ gamma) (t0 : ℝ) (c0 : ℂ) (t : ℝ) :
    HasDerivAt (originalCurveRootTransport S side gamma t0 c0)
      ((2*Complex.I)*(actualBoundaryCurveScalarIntegrand S side gamma t : ℂ)*
        originalCurveRootTransport S side gamma t0 c0 t) t :=
  rootScalarTransport_hasDerivAt _
    (actualBoundaryCurveScalarIntegrand_continuous S side gamma hgamma) t0 c0 t

/-- The coefficient-built homotopy-invariant path multiplier is the endpoint
of the forward original-coefficient ODE. Curve readback is literal; partition,
phase gradients and integrability are supplied by the retained actual FTC. -/
theorem originalRootPathMultiplier_eq_transport
    {x y : Complement (ASDGeometry.endKnot (K := K) side)} (p : Path x y)
    (gamma : ℝ → Complement (ASDGeometry.endKnot (K := K) side))
    (hgamma : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ gamma)
    (length : ℝ) (hlength : 0 < length)
    (hread : ∀ t : unitInterval, p t = gamma (length*(t : ℝ))) (c0 : ℂ) :
    originalRootPathMultiplier S hAb side p*c0 =
      originalCurveRootTransport S side gamma 0 c0 length := by
  unfold originalRootPathMultiplier originalCurveRootTransport rootScalarTransport rootPhase rootPrimitive
  rw [actualSmoothScalarPathValue_eq_intervalIntegral S hAb side p gamma hgamma length hlength hread]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21CurveTransport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21CurveTransport.originalCurveRootTransport_hasDerivAt
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21CurveTransport.originalRootPathMultiplier_eq_transport
