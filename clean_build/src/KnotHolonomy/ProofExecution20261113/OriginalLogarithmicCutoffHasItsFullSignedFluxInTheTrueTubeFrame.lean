import KnotHolonomy.ProofExecution20261113.OriginalRadialColoredFluxIsTheSignedNativeAngularLongitudeMinor
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCutoffDifferential
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCutoffEnergy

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
open DiagonalCutoff NormalCone KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ProofExecution20261113.OriginalRadialColoredFluxIsTheSignedNativeAngularLongitudeMinor

namespace KnotHolonomy.ProofExecution20261113.OriginalLogarithmicCutoffHasItsFullSignedFluxInTheTrueTubeFrame

theorem the_actual_native_cutoff_has_the_exact_radial_slope_and_signed_hilbert_minor :
  ∀ (K : Representative) (ν : ℝ), 0 < ν →
    ∀ (x : nativeTubeSourceOpen K), ‖x.1.2‖ ≤ innerRadius K →
    let p := nativeTubeParam K x
    let e := nativeTubeConeFrame K ν x
    ∀ (L : ℝ), 0 < L →
    let ξ := mvfderiv (𝓡 3) (nativeCutoff K L) p
    ξ (e 0) = 0 ∧ ξ (e 1) = cutoffSlope L ‖x.1.2‖ ∧ ξ (e 2) = 0 ∧
    ∀ (a b : NativeOneForm K p) (a₀ a₂ b₀ b₂ : ℝ),
      SU2HilbertTrace.toMatrix (a (e 0)) = a₀ • KnotHolonomy.Analysis.SU2AngularConnection.H →
      SU2HilbertTrace.toMatrix (a (e 2)) = a₂ • KnotHolonomy.Analysis.SU2AngularConnection.H →
      SU2HilbertTrace.toMatrix (b (e 0)) = b₀ • KnotHolonomy.Analysis.SU2AngularConnection.H →
      SU2HilbertTrace.toMatrix (b (e 2)) = b₂ • KnotHolonomy.Analysis.SU2AngularConnection.H →
      nativeConeOneFormInner K ν 1 p
        (patchedConeHodgeTwo K ν 1 p (scalarColoredWedge K p ξ a)) b = cutoffSlope L ‖x.1.2‖ * (a₂ * b₀ - a₀ * b₂) := by
  intro K ν hν x hx p e L hL ξ
  have hp := nativeTubeParam_mem_puncturedTube K x
  have hd : MDifferentiableAt sourceModel 𝓘(ℝ, ℝ)
      (fun y : Source => planeCutoff L y.2) (tubeInverse K (nativeTubeParam K x)) :=
    (((planeCutoff_contDiff hL).contMDiff.comp contMDiff_snd).mdifferentiable
      (by simp)).mdifferentiableAt
  have hframe (i : Fin 3) :
      ξ (e i) = cutoffDifferential L x.1.2 (tubeConeSourceFrame K ν x.1 i).2 := by
    change mvfderiv (𝓡 3) (nativeCutoff K L) (nativeTubeParam K x)
      (nativeTubeConeFrame K ν x i) = _
    rw [scalar_mvfderiv_germ K (nativeCutoff_tube_germ K L hp)]
    change mvfderiv (𝓡 3) (nativeTubeScalar K (fun y : Source => planeCutoff L y.2))
      (nativeTubeParam K x) (nativeTubeConeFrame K ν x i) = _
    rewrite [nativeTubeScalar_mvfderiv K hp hd, ContinuousLinearMap.comp_apply,
      nativeTubeConeFrame_inverse, tubeInverse_nativeTubeParam, sourcePlaneCutoff_mvfderiv hL,
      planeCutoff_fderiv hL]
    rfl
  have h₀ : ξ (e 0) = 0 := by
    rw [hframe]
    exact map_zero (cutoffDifferential L x.1.2)
  have h₁ : ξ (e 1) = cutoffSlope L ‖x.1.2‖ := by
    rw [hframe]
    change cutoffSlope L ‖x.1.2‖ * radialForm x.1.2 (radialUnit x.1.2) = _
    rw [radialForm_radialUnit x.property.2, mul_one]
  have h₂ : ξ (e 2) = 0 := by
    rw [hframe]
    change cutoffSlope L ‖x.1.2‖ * radialForm x.1.2 (coneAngularUnit ν x.1.2) = _
    rw [radialForm_coneAngularUnit, mul_zero]
  refine ⟨h₀, h₁, h₂, ?_⟩
  intro a b a₀ a₂ b₀ b₂
  exact the_actual_hilbert_flux_of_a_radial_covector_has_the_signed_longitude_angular_minor_in_true_speed_order
    K ν hν x hx ξ a b (cutoffSlope L ‖x.1.2‖) a₀ a₂ b₀ b₂ h₀ h₁ h₂

end KnotHolonomy.ProofExecution20261113.OriginalLogarithmicCutoffHasItsFullSignedFluxInTheTrueTubeFrame
