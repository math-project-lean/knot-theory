import KnotHolonomy.Dots.Development.SphereIntegration.ConeCurlGreenIntegral
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeSmoothScalarProduct
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeOneFormInner
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeHodge
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCollarAdmission
import KnotHolonomy.FullContracts20261013.FloerConstruction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane

open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SingularAnalysis.FixedCone GaugeGeometry ReferenceConnection
open ManifoldConnections SU2HilbertTrace SU2OneForm BoundaryTransport
open scoped _root_.Topology ContDiff Manifold InnerProductSpace Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12500000
set_option maxRecDepth 9000
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization

namespace KnotHolonomy.ProofExecution20261113.OriginalRadialColoredFluxIsTheSignedNativeAngularLongitudeMinor

private theorem innerOnGenerator {v w : HilbertSU2} {s t : ℝ}
    (hv : SU2HilbertTrace.toMatrix v = s • KnotHolonomy.Analysis.SU2AngularConnection.H)
    (hw : SU2HilbertTrace.toMatrix w = t • KnotHolonomy.Analysis.SU2AngularConnection.H) :
    ⟪v, w⟫_ℝ = s * t := by
  rw [SU2HilbertTrace.inner_eq_neg_half_trace, hv, hw, smul_mul_assoc, mul_smul_comm,
    Matrix.trace_smul, Matrix.trace_smul]
  simp [KnotHolonomy.Analysis.SU2AngularConnection.H, Matrix.trace,
    Fin.sum_univ_two, Complex.real_smul, Complex.mul_re]
  ring

theorem the_actual_hilbert_flux_of_a_radial_covector_has_the_signed_longitude_angular_minor_in_true_speed_order :
  ∀ (K : Representative) (ν : ℝ), 0 < ν →
    ∀ (x : nativeTubeSourceOpen K), ‖x.1.2‖ ≤ innerRadius K →
    let p := nativeTubeParam K x
    let e := nativeTubeConeFrame K ν x
    ∀ (ξ : TangentSpace (𝓡 3) p →L[ℝ] ℝ) (a b : NativeOneForm K p)
      (d a₀ a₂ b₀ b₂ : ℝ), ξ (e 0) = 0 → ξ (e 1) = d → ξ (e 2) = 0 →
      SU2HilbertTrace.toMatrix (a (e 0)) = a₀ • KnotHolonomy.Analysis.SU2AngularConnection.H →
      SU2HilbertTrace.toMatrix (a (e 2)) = a₂ • KnotHolonomy.Analysis.SU2AngularConnection.H →
      SU2HilbertTrace.toMatrix (b (e 0)) = b₀ • KnotHolonomy.Analysis.SU2AngularConnection.H →
      SU2HilbertTrace.toMatrix (b (e 2)) = b₂ • KnotHolonomy.Analysis.SU2AngularConnection.H →
      nativeConeOneFormInner K ν 1 p
        (patchedConeHodgeTwo K ν 1 p (scalarColoredWedge K p ξ a)) b = d * (a₂ * b₀ - a₀ * b₂) := by
  intro K ν hν x hx p e ξ a b d a₀ a₂ b₀ b₂ h₀ h₁ h₂ ha₀ ha₂ hb₀ hb₂
  let W := scalarColoredWedge K p ξ a
  have hstar := patchedConeHodgeTwo_nativeTubeFrame K hν 1 x hx W
    (scalarColoredWedge_self K p ξ a)
  change nativeConeOneFormInner K ν 1 (nativeTubeParam K x)
    (patchedConeHodgeTwo K ν 1 (nativeTubeParam K x) W) b = _
  rw [nativeConeOneFormInner_nativeTubeParam K hν 1 x hx, Fin.sum_univ_three,
    hstar 0, hstar 1, hstar 2]
  change ⟪W (e 1) (e 2), b (e 0)⟫_ℝ + ⟪W (e 2) (e 0), b (e 1)⟫_ℝ +
    ⟪W (e 0) (e 1), b (e 2)⟫_ℝ = _
  simp only [W, scalarColoredWedge_apply, h₀, h₁, h₂, zero_smul, sub_zero,
    zero_sub, inner_zero_left, inner_neg_left, real_inner_smul_left,
    innerOnGenerator ha₂ hb₀, innerOnGenerator ha₀ hb₂]
  ring

end KnotHolonomy.ProofExecution20261113.OriginalRadialColoredFluxIsTheSignedNativeAngularLongitudeMinor
