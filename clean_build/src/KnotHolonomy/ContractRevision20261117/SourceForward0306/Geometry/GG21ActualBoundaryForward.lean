import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21MatrixForwardODE
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21CurveTransport
noncomputable section
set_option autoImplicit false
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualBoundaryForward
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts ASDAdjoint
open KnotHolonomy.ContractRevision20261031.ActualNormalMeridianScalarLimit
open GG21AdjointForward GG21MatrixForwardODE GG21ScalarBoundary
universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hAb : AbelianBoundary S) (side : Bool)

def originalBoundaryAdjointCurve
    (gamma : ℝ → Complement (ASDGeometry.endKnot (K := K) side))
    (t0 : ℝ) (A : AdjointModel) (t : ℝ) : AdjointModel :=
  givenAdjointCurve (actualBoundaryCurveScalarIntegrand S side gamma) t0 A t

include hAb in
theorem originalBoundaryAdjointCurve_matrix_ODE
    (gamma : ℝ → Complement (ASDGeometry.endKnot (K := K) side))
    (hgamma : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ gamma) (t0 : ℝ) (A : AdjointModel) (t : ℝ) :
    HasDerivAt (fun s=>modelMatrix (originalBoundaryAdjointCurve S side gamma t0 A s))
      (-((S.boundary side).val (gamma t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) gamma t 1) *
          modelMatrix (originalBoundaryAdjointCurve S side gamma t0 A t) -
        modelMatrix (originalBoundaryAdjointCurve S side gamma t0 A t) *
          (S.boundary side).val (gamma t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) gamma t 1))) t := by
  rw [originalBoundaryScalar_reassembles S hAb side]
  exact givenAdjointCurve_matrix_deriv _
    (actualBoundaryCurveScalarIntegrand_continuous S side gamma hgamma) t0 A t
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualBoundaryForward
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualBoundaryForward.originalBoundaryAdjointCurve_matrix_ODE
