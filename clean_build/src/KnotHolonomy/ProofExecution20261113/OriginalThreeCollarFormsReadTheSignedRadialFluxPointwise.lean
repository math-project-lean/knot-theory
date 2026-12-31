import KnotHolonomy.ProofExecution20261113.OriginalCollarFormInThePositiveConeFrameHasItsTrueSpeedAndActualAngularRate
import KnotHolonomy.ProofExecution20261113.OriginalLogarithmicCutoffHasItsFullSignedFluxInTheTrueTubeFrame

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
open NormalCone
open DiagonalCutoff KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ProofExecution20261113.OriginalLogarithmicCutoffHasItsFullSignedFluxInTheTrueTubeFrame
open KnotHolonomy.ProofExecution20261113.OriginalCollarFormInThePositiveConeFrameHasItsTrueSpeedAndActualAngularRate

namespace KnotHolonomy.ProofExecution20261113.OriginalThreeCollarFormsReadTheSignedRadialFluxPointwise

theorem the_actual_three_native_collar_forms_give_the_complete_signed_tube_flux_with_the_original_slope_and_speed :
  ∀ (K : Representative) (ν : ℝ), 0 < ν →
    ∀ (A B C : TangentMatrixForm (𝓡 3) (M := Complement K))
      (f g h : ℝ) (α β γ : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
      (R : ℝ), NativeCollarNormalForm K A f α R →
      NativeCollarNormalForm K B g β R → NativeCollarNormalForm K C h γ R →
      ∀ a b : ConeSmoothOneForm K HilbertSU2,
      (∀ p v, SU2HilbertTrace.toMatrix (a p v) = A p v - B p v) →
      (∀ p v, SU2HilbertTrace.toMatrix (b p v) = C p v - B p v) →
      ∀ (L : ℝ), 0 < L →
      let c := fun (δ : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (s : Circle) =>
        δ s (angularDirection s)
      let T := fun s => (g - f) * (c γ s - c β s) - (c α s - c β s) * (g - h)
      ∀ (x : nativeTubeSourceOpen K), ‖x.1.2‖ < R → ‖x.1.2‖ ≤ innerRadius K →
      let p := nativeTubeParam K x
      nativeConeOneFormInner K ν 1 p
        (patchedConeHodgeTwo K ν 1 p
          (scalarColoredWedge K p (mvfderiv (𝓡 3) (nativeCutoff K L) p) (a p))) (b p) =
          cutoffSlope L ‖x.1.2‖ * (ν / ‖x.1.2‖) * (T x.1.1 / tubeLongitudinalSpeed K x.1.1) := by
  intro K ν hν A B C f g h α β γ R hA hB hC a b ha hb L hL c T x hx hinner p
  obtain ⟨_, hA₀, _, hA₂⟩ :=
    the_whole_native_collar_is_diagonal_and_its_genuine_positive_cone_frame_keeps_both_speed_and_angular_rate
      K ν A f α R hA x hx
  obtain ⟨_, hB₀, _, hB₂⟩ :=
    the_whole_native_collar_is_diagonal_and_its_genuine_positive_cone_frame_keeps_both_speed_and_angular_rate
      K ν B g β R hB x hx
  obtain ⟨_, hC₀, _, hC₂⟩ :=
    the_whole_native_collar_is_diagonal_and_its_genuine_positive_cone_frame_keeps_both_speed_and_angular_rate
      K ν C h γ R hC x hx
  obtain ⟨_, _, _, hminor⟩ :=
    the_actual_native_cutoff_has_the_exact_radial_slope_and_signed_hilbert_minor K ν hν x hinner L hL
  let s := x.1.1
  let v := tubeLongitudinalSpeed K s
  let w := ν / ‖x.1.2‖
  refine (hminor (a p) (b p)
    (c α s / v - c β s / v) (-f * w - -g * w)
    (c γ s / v - c β s / v) (-h * w - -g * w)
    ?_ ?_ ?_ ?_).trans ?_
  · rw [ha, hA₀, hB₀, sub_smul]
  · rw [ha, hA₂, hB₂, sub_smul]
  · rw [hb, hC₀, hB₀, sub_smul]
  · rw [hb, hC₂, hB₂, sub_smul]
  · unfold T v w s
    simp only [div_eq_mul_inv]
    ring

end KnotHolonomy.ProofExecution20261113.OriginalThreeCollarFormsReadTheSignedRadialFluxPointwise
