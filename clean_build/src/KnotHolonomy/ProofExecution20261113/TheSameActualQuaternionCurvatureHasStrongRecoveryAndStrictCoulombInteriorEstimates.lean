import KnotHolonomy.ProofExecution20261113.TheAlternatingNineSlotsAndHamiltonCommutatorDefineTheTrueContinuousThreeComponentCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import Mathlib.Analysis.Quaternion
import KnotHolonomy.ProofExecution20261113.TheCoulombCurvatureMapOnASmallClosedBallHasAQuantitativeInverseAndStrictInteriorLimits
import KnotHolonomy.ProofExecution20261113.TheTrueSymmetricSecondDerivativeIdentifiesTheClosedGradientJetsWithExactlyTheCurlKernel
import KnotHolonomy.ProofExecution20261113.TheActualThreeNeumannSlotsGiveStrongCoulombLimitsAndUniformHalfRadiusForSmallCurvature
import KnotHolonomy.ProofExecution20261113.ActualFirstJetMultiplicationGivesTheExteriorProductAndTheLeibnizRuleInEverySquareIntegrableSlot

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry
open KnotHolonomy.ProofExecution20261113.TheAlternatingNineSlotsAndHamiltonCommutatorDefineTheTrueContinuousThreeComponentCurvature
open KnotHolonomy.ProofExecution20261113.TheCoulombCurvatureMapOnASmallClosedBallHasAQuantitativeInverseAndStrictInteriorLimits
open KnotHolonomy.ProofExecution20261113.TheTrueSymmetricSecondDerivativeIdentifiesTheClosedGradientJetsWithExactlyTheCurlKernel
open KnotHolonomy.ProofExecution20261113.TheActualThreeNeumannSlotsGiveStrongCoulombLimitsAndUniformHalfRadiusForSmallCurvature
open KnotHolonomy.ProofExecution20261113.ActualFirstJetMultiplicationGivesTheExteriorProductAndTheLeibnizRuleInEverySquareIntegrableSlot

namespace KnotHolonomy.ProofExecution20261113.TheSameActualQuaternionCurvatureHasStrongRecoveryAndStrictCoulombInteriorEstimates

universe u

theorem the_actual_free_ball_curvature_map_has_the_same_closed_small_coulomb_inverse_and_strict_margin :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    let grad := fun (f : E → ℝ) (p : E) =>
      (WithLp.toLp 2 (fun i : Fin 3 => d i f p) : E)
    let Y := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let sk := fun (v : V) => (WithLp.toLp 2
      (fun ij : Fin 3 × Fin 3 => v ij.1.succ ij.2 - v ij.2.succ ij.1) : Y)
    let Z := {z : H | ∃ b : E → E, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ] jet b)}
    let Agrad := {z : H | ∃ u : E → ℝ, ContDiff ℝ 2 u ∧ (⇑z =ᵐ[μ] jet (grad u))}
    let Y₂ := Lp Y 2 μ
    let wedge := fun (v w : E) => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
      v ij.1 * w ij.2 - v ij.2 * w ij.1) : Y)
    let Q₀ := Quaternion ℝ
    let A := fun (a : Fin 3 → H) (p : E) (i : Fin 4) (j : Fin 3) =>
      (⟨0, a 0 p i j, a 1 p i j, a 2 p i j⟩ : Q₀)
    let curv := fun (a : Fin 3 → H) (p : E) (i j : Fin 3) =>
      A a p i.succ j - A a p j.succ i + (A a p 0 i * A a p 0 j - A a p 0 j * A a p 0 i)
    let U := Fin 3 → H
    let V₀ := Fin 3 → Y₂
    let read := fun (f : V₀) (p : E) (i j : Fin 3) =>
      (⟨0, f 0 p (i,j), f 1 p (i,j), f 2 p (i,j)⟩ : Q₀)
    let K := Metric.closedBall (0 : E) 1
    let X := C(↥K, ℝ)
    letI : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩
    let ext := fun (u : X) (x : E) => if h : x ∈ K then u ⟨x, h⟩ else 0
    let cross := fun (g b : E) => (WithLp.toLp 2
      (Fin.cases (motive := fun _ : Fin 4 => E) 0 (fun i => g i • b)) : V)
    ∀ (W G : Submodule ℝ H) (R : H →L[ℝ] H) (C : H →L[ℝ] Lp Y 2 μ),
      closure (W : Set H) = closure Z → G ≤ W → (G : Set H) ⊆ Agrad →
      Set.range R = closure (G : Set H) → (∀ x, R (R x) = R x) →
      (∀ z, ⇑(C z) =ᵐ[μ] fun p => sk (z p)) →
      (∀ z ∈ closure (W : Set H), ‖z - R z‖ ^ 2 ≤ (3/4 : ℝ) * ‖C (z - R z)‖ ^ 2) →
      ∀ (J : H →L[ℝ] Lp E 6 μ) (M : X × H →L[ℝ] H →L[ℝ] H),
        (∀ z ∈ closure (W : Set H), ⇑(J z) =ᵐ[μ] fun p => z p 0) →
      (∀ (u : X) (z w : H), ⇑(M (u,z) w) =ᵐ[μ] fun p =>
        ext u p • w p + cross (J z p) (J w p)) →
      let T := {x : U | ∀ i, x i ∈ closure (W : Set H) ∧ R (x i) = 0}
      ∃ D : H →L[ℝ] H →L[ℝ] Y₂,
      (∀ z ∈ closure (W : Set H), ∀ w ∈ closure (W : Set H),
        ⇑(D z w) =ᵐ[μ] fun p => wedge (z p 0) (w p 0)) ∧
      ∃ Q : U →L[ℝ] U →L[ℝ] V₀,
        (∀ a b : U, Q a b = ![(2 : ℝ) • D (a 1) (b 2), (2 : ℝ) • D (a 2) (b 0),
          (2 : ℝ) • D (a 0) (b 1)]) ∧ ‖Q‖ ≤ 2 * ‖D‖ ∧
        let F := fun (x : U) i => C (x i) + Q x x i
        Continuous F ∧
        (∀ a b, ‖F a - F b‖ ≤ (‖C‖ + ‖Q‖ * (‖a‖ + ‖b‖)) * ‖a - b‖) ∧
        (∀ a : U, (∀ k, a k ∈ closure (W : Set H)) →
          ∀ᵐ p ∂μ, ∀ i j, read (F a) p i j = curv a p i j) ∧
      ∀ (r K : ℝ), 0 < r → 0 ≤ K →
      ∃ δ ε : ℝ, 0 < δ ∧ δ ≤ r ∧ 0 < ε ∧ 2 * ‖Q‖ * δ ≤ 1 / 2 ∧
        2 * K * ε < δ / 2 ∧
        let A := T ∩ Metric.closedBall (0 : U) δ
        (∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ 2 * ‖F x - F y‖) ∧
        (∀ x ∈ A, ‖x‖ ≤ 2 * ‖F x‖ ∧
          (∀ η : ℝ, η ≤ ε → ‖F x‖ ≤ K * η → ‖x‖ ≤ 2 * K * η ∧ ‖x‖ < δ / 2)) ∧
        IsClosed (F '' A) ∧
        ∀ (x : ℕ → U) (y : V₀), (∀ n, x n ∈ A) → Tendsto (fun n => F (x n)) atTop (𝓝 y) →
          ∃ z ∈ A, Tendsto x atTop (𝓝 z) ∧ F z = y ∧
            (∀ w ∈ A, F w = y → w = z) ∧
            (∀ n, ‖x n - z‖ ≤ 2 * ‖F (x n) - y‖) ∧
            (∀ η : ℝ, η ≤ ε → ‖y‖ ≤ K * η → ‖z‖ ≤ 2 * K * η ∧ ‖z‖ < δ / 2) := by
  dsimp only
  intro W G R C hW hGW hGA hR hRR hC hEstimate J M hJ hM
  obtain ⟨_, D, _, _, _, hProduct, _⟩ :=
    the_continuous_two_form_action_and_the_true_alternating_product_satisfy_the_complete_leibniz_identity
      C J M hC hM
  have hD : ∀ z ∈ closure (W : Set _), ∀ w ∈ closure (W : Set _),
      ⇑(D z w) =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict (Metric.ball 0 1)]
        fun p => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
          z p 0 ij.1 * w p 0 ij.2 - z p 0 ij.2 * w p 0 ij.1) :
            EuclideanSpace ℝ (Fin 3 × Fin 3)) := by
    intro z hz w hw
    filter_upwards [(hProduct z w).2.1, hJ z hz, hJ w hw] with p hp hjz hjw
    rw [hp, hjz, hjw]
  obtain ⟨Q, hQ, hQnorm, hContinuous, hDifference, hCurvature⟩ :=
    the_three_cyclic_wedges_and_the_same_weak_skew_jet_realize_the_full_ordered_quaternion_curvature
      W C D hC hD
  exact ⟨D, hD, Q, hQ, hQnorm, hContinuous, hDifference, hCurvature,
    the_true_three_slot_neumann_kernel_and_exterior_derivative_force_strong_limits_with_the_same_small_radius
      W G R C hW hGW hGA hR hRR hC hEstimate Q⟩

end KnotHolonomy.ProofExecution20261113.TheSameActualQuaternionCurvatureHasStrongRecoveryAndStrictCoulombInteriorEstimates
