import KnotHolonomy.ProofExecution20261113.TheCoulombCurvatureMapOnASmallClosedBallHasAQuantitativeInverseAndStrictInteriorLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.TheTrueSymmetricSecondDerivativeIdentifiesTheClosedGradientJetsWithExactlyTheCurlKernel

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
open KnotHolonomy.ProofExecution20261113.TheCoulombCurvatureMapOnASmallClosedBallHasAQuantitativeInverseAndStrictInteriorLimits
open KnotHolonomy.ProofExecution20261113.TheTrueSymmetricSecondDerivativeIdentifiesTheClosedGradientJetsWithExactlyTheCurlKernel

namespace KnotHolonomy.ProofExecution20261113.TheActualThreeNeumannSlotsGiveStrongCoulombLimitsAndUniformHalfRadiusForSmallCurvature

universe u

theorem the_true_three_slot_neumann_kernel_and_exterior_derivative_force_strong_limits_with_the_same_small_radius :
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
    let A := {z : H | ∃ u : E → ℝ, ContDiff ℝ 2 u ∧ (⇑z =ᵐ[μ] jet (grad u))}
    ∀ (W G : Submodule ℝ H) (R : H →L[ℝ] H) (C : H →L[ℝ] Lp Y 2 μ),
      closure (W : Set H) = closure Z → G ≤ W → (G : Set H) ⊆ A →
      Set.range R = closure (G : Set H) → (∀ x, R (R x) = R x) →
      (∀ z, ⇑(C z) =ᵐ[μ] fun p => sk (z p)) →
      (∀ z ∈ closure (W : Set H), ‖z - R z‖ ^ 2 ≤ (3/4 : ℝ) * ‖C (z - R z)‖ ^ 2) →
      let U := Fin 3 → H
      let V₀ := Fin 3 → Lp Y 2 μ
      let T := {x : U | ∀ i, x i ∈ closure (W : Set H) ∧ R (x i) = 0}
      ∀ Q : U →L[ℝ] U →L[ℝ] V₀,
        let F := fun (x : U) i => C (x i) + Q x x i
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
  intro E e V jet B μ H d grad Y sk Z A W G R C hW hGW hGA hR hRR hC hEstimate U V₀ T Q F r K hr hK
  have hResidual :
      ∀ x ∈ closure (W : Set H), ∀ y ∈ closure (W : Set H),
        ‖(x - R x) - (y - R y)‖ ^ 2 ≤ (3/4 : ℝ) * ‖C x - C y‖ ^ 2 :=
    (symmetric_derivatives_and_the_closed_div_curl_estimate_identify_every_curl_free_jet_as_a_fixed_gradient
      W G R C hW hGW hGA hR hRR hC hEstimate).2.2.2.1

  let D : U →L[ℝ] V₀ :=
    ContinuousLinearMap.pi fun i : Fin 3 =>
      C.comp (ContinuousLinearMap.proj i)
  have hD_apply (x : U) (i : Fin 3) : D x i = C (x i) := rfl

  have hTdef :
      T = ⋂ i : Fin 3,
        ((fun x : U => x i) ⁻¹' closure (W : Set H)) ∩
        ((fun x : U => R (x i)) ⁻¹' ({0} : Set H)) := by
    ext x
    simp only [T, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff]
  have hTclosed : IsClosed T := by
    rw [hTdef]
    refine isClosed_iInter fun i => ?_
    have hproj : Continuous (fun x : U => x i) := continuous_apply i
    exact (isClosed_closure.preimage hproj).inter
      (isClosed_singleton.preimage (R.continuous.comp hproj))
  have hTzero : (0 : U) ∈ T := by
    intro i
    change (0 : H) ∈ closure (W : Set H) ∧ R 0 = 0
    exact ⟨subset_closure W.zero_mem, R.map_zero⟩

  have hCoercive : ∀ x ∈ T, ∀ y ∈ T, ‖x - y‖ ≤ ‖D x - D y‖ := by
    intro x hx y hy
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg (D x - D y))).2
    intro i
    obtain ⟨hxW, hxR⟩ := hx i
    obtain ⟨hyW, hyR⟩ := hy i
    have hsq := hResidual (x i) hxW (y i) hyW
    rw [hxR, hyR, sub_zero, sub_zero] at hsq
    have hcomponent : ‖x i - y i‖ ≤ ‖C (x i) - C (y i)‖ := by
      by_contra! hlt
      have hsq_lt := mul_self_lt_mul_self (norm_nonneg (C (x i) - C (y i))) hlt
      have hsq_nonneg := sq_nonneg ‖C (x i) - C (y i)‖
      nlinarith only [hsq, hsq_lt, hsq_nonneg]
    change ‖x i - y i‖ ≤ ‖D x - D y‖
    calc
      ‖x i - y i‖ ≤ ‖C (x i) - C (y i)‖ := hcomponent
      _ = ‖(D x - D y) i‖ := by rw [Pi.sub_apply, hD_apply, hD_apply]
      _ ≤ ‖D x - D y‖ := norm_le_pi_norm _ _
  have hF : F = fun x : U => D x + Q x x := by
    funext x i
    change C (x i) + Q x x i = D x i + Q x x i
    rw [hD_apply]
  rw [hF]
  exact the_small_quadratic_perturbation_of_a_coercive_linear_map_preserves_distances_and_closes_with_strict_margin
    U V₀ T D Q hTclosed hTzero hCoercive r K hr hK

end KnotHolonomy.ProofExecution20261113.TheActualThreeNeumannSlotsGiveStrongCoulombLimitsAndUniformHalfRadiusForSmallCurvature

