import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24FrameRegularity
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24PhaseDerivative
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Manifold
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261114 ActualSmoothScalarPeriod075 ActualSmoothScalarCurveFTC075
open KnotHolonomy.ContractRevision20261031.ActualNormalMeridianScalarLimit
open GG20 GG22 GG21ConjugationFunctor GG21DiagonalAdjoint GG21ScalarBoundary

theorem actualCartan_commute (c e : Circle) (A : AdjointModel) :
    cartanAdjoint c (cartanAdjoint e A)=cartanAdjoint e (cartanAdjoint c A) := by
  rw [←cartanAdjoint_mul,←cartanAdjoint_mul,mul_comm]

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
include hS hPositive anchor D20

/-- The constructed global frame satisfies the original boundary matrix ODE
along every actual continuous cover lift with a smooth projected curve.
This is a proved parallel equation, not an extra flatness/holonomy premise. -/
theorem actualChosenCoverModelFrame_curve_matrix_ODE
    (L : ℝ→ActualBoundaryCover x d n) (t : ℝ) (hL : ContinuousAt L t)
    (hbeta : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 3) ∞
      (fun s=>actualBoundaryCoverProjection x d n (L s)) t) (A : AdjointModel) :
    let beta := fun s=>actualBoundaryCoverProjection x d n (L s)
    let F := fun s=>modelMatrix (actualChosenCoverModelFrame x d S hAb (L s) A)
    HasDerivAt F (-((S.boundary true).val (beta t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) beta t 1)*F t-
      F t*(S.boundary true).val (beta t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) beta t 1))) t := by
  let a := L t
  let beta := fun s=>actualBoundaryCoverProjection x d n (L s)
  let P := actualSmoothScalarPhaseFamily S hAb true (beta t)
  let phi := fun s=>P.phase (beta s)
  let A0 := actualChosenCoverModelFrame x d S hAb a A
  have hp := smoothScalarPhasePatch_curve_hasDerivAt S true P beta t hbeta P.center_mem
  have hd := actualCartan_phase_matrix_deriv A0 phi t
    (actualBoundaryCurveScalarIntegrand S true beta t) hp
  have hg := (actualChosenCoverModelFrame_germ x d S hS hAb hPositive anchor D20 a).comp_tendsto hL
  have he : (fun s=>modelMatrix (actualChosenCoverModelFrame x d S hAb (L s) A)) =ᶠ[𝓝 t]
      (fun s=>modelMatrix (cartanAdjoint (Circle.exp (phi s)) A0)) := by
    filter_upwards [hg] with s hs
    have hv := congrArg (fun Q : AdjointModel ≃ₗᵢ[ℝ] AdjointModel=>Q A) hs
    change actualChosenCoverModelFrame x d S hAb (L s) A=
      actualChosenCoverModelFrame x d S hAb a (cartanAdjoint (Circle.exp (phi s)) A) at hv
    rw [hv]
    congr 1
    exact actualCartan_commute _ _ A
  have hd' := hd.congr_of_eventuallyEq he
  have hv := he.self_of_nhds
  dsimp only at hv
  rw [←hv] at hd'
  change HasDerivAt (fun s=>modelMatrix (actualChosenCoverModelFrame x d S hAb (L s) A)) _ t
  rw [originalBoundaryScalar_reassembles S hAb true (beta t)
    (mfderiv 𝓘(ℝ,ℝ) (𝓡 3) beta t 1)]
  exact hd'
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualChosenCoverModelFrame_curve_matrix_ODE
