import KnotHolonomy.ProofExecution20261113.QuaternionConjugationOnTheFullNineSlotsIsAContinuousRotationOfActualCurvatures
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import Mathlib.Analysis.Quaternion
import KnotHolonomy.ProofExecution20261113.BothQuaternionActionsLiftThroughTheSameContinuousBilinearMapAndEveryAlmostLinearReading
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
open KnotHolonomy.ProofExecution20261113.QuaternionConjugationOnTheFullNineSlotsIsAContinuousRotationOfActualCurvatures
open KnotHolonomy.ProofExecution20261113.BothQuaternionActionsLiftThroughTheSameContinuousBilinearMapAndEveryAlmostLinearReading
open KnotHolonomy.ProofExecution20261113.ActualFirstJetMultiplicationGivesTheExteriorProductAndTheLeibnizRuleInEverySquareIntegrableSlot

namespace KnotHolonomy.ProofExecution20261113.TheUniformQuaternionGaugeAndStrongTwoFormLimitsDetermineTheSameConjugatedCurvature

universe u

theorem the_given_multiplication_and_skew_jet_transport_all_nine_strong_curvature_slots :
  let E := EuclideanSpace ℝ (Fin 3)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let K := Metric.closedBall (0 : E) 1
    let X := C(↥K, ℝ)
    letI : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩
    let ext := fun (u : X) (x : E) => if h : x ∈ K then u ⟨x, h⟩ else 0
    let cross := fun (g b : E) => (WithLp.toLp 2
      (Fin.cases (motive := fun _ : Fin 4 => E) 0 (fun i => g i • b)) : V)
    let Y := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let sk := fun (v : V) => (WithLp.toLp 2
      (fun ij : Fin 3 × Fin 3 => v ij.1.succ ij.2 - v ij.2.succ ij.1) : Y)
    let Y₂ := Lp Y 2 μ
    let Q₀ := Quaternion ℝ
    let V₀ := Fin 3 → Y₂
    let quat := fun (v : Fin 4 → ℝ) => (⟨v 0, v 1, v 2, v 3⟩ : Q₀)
    let val := fun (v : Fin 4 → X) (p : E) => quat (fun k => ext (v k) p)
    let slot := fun (w : Fin 4 → Y₂) (p : E) (i j : Fin 3) =>
      quat (fun k => w k p (i,j))
    let read := fun (f : V₀) (p : E) (i j : Fin 3) =>
      (⟨0, f 0 p (i,j), f 1 p (i,j), f 2 p (i,j)⟩ : Q₀)
    ∀ (C : H →L[ℝ] Y₂) (J : H →L[ℝ] Lp E 6 μ)
      (M : X × H →L[ℝ] H →L[ℝ] H),
      (∀ z, ⇑(C z) =ᵐ[μ] fun p => sk (z p)) →
      (∀ (u : X) (z w : H), ⇑(M (u,z) w) =ᵐ[μ] fun p =>
        ext u p • w p + cross (J z p) (J w p)) →
      ∃ (Rot : (Fin 4 → X) × V₀ → V₀) (c : ℝ), Continuous Rot ∧ 0 < c ∧
        (∀ v f, ‖Rot (v,f)‖ ≤ c * ‖v‖ ^ 2 * ‖f‖) ∧
        (∀ (v : Fin 4 → X) (f h : V₀), h = Rot (v,f) ↔
          ∀ᵐ p ∂μ, ∀ i j, read h p i j = val v p * read f p i j * star (val v p)) ∧
        ∀ (u : ℕ → Fin 4 → X) (f h : ℕ → V₀) (v : Fin 4 → X) (g : V₀),
          Tendsto u atTop (𝓝 v) → Tendsto f atTop (𝓝 g) →
          (∀ n, ∀ᵐ p ∂μ, ∀ i j, read (h n) p i j =
            val (u n) p * read (f n) p i j * star (val (u n) p)) →
          Tendsto h atTop (𝓝 (Rot (v,g))) := by
  intro E V B μ H K X ext cross Y sk Y₂ Q₀ V₀ quat val slot read C J M hC hM
  obtain ⟨U, _, hU, _⟩ :=
    the_continuous_two_form_action_and_the_true_alternating_product_satisfy_the_complete_leibniz_identity
      C J M hC hM
  obtain ⟨L, R, _, _, _, _, hLift⟩ :=
    the_ordered_hamilton_products_lift_bilinearly_and_each_two_term_almost_linear_reading_is_exact X Y₂ U
  have hActions (v : Fin 4 → X) (w : Fin 4 → Y₂) :
      ∀ᵐ p ∂μ, ∀ i j : Fin 3, slot (L v w) p i j = val v p * slot w p i j ∧
        slot (R v w) p i j = slot w p i j * val v p := by
    have hPairwise (i j : Fin 3) : ∀ᵐ p ∂μ,
        slot (L v w) p i j = val v p * slot w p i j ∧
          slot (R v w) p i j = slot w p i j * val v p := by
      let θ : Y₂ → E → ℝ := fun z p => z p (i, j)
      have hAdd (z w : Y₂) : ∀ᵐ p ∂μ, θ (z + w) p = θ z p + θ w p := by
        filter_upwards [Lp.coeFn_add z w] with p hp
        change (z + w) p (i, j) = z p (i, j) + w p (i, j)
        exact congrArg (fun y : Y => y (i, j)) hp
      have hSMul (r : ℝ) (z : Y₂) : ∀ᵐ p ∂μ, θ (r • z) p = r * θ z p := by
        filter_upwards [Lp.coeFn_smul r z] with p hp
        change (r • z) p (i, j) = r * z p (i, j)
        exact congrArg (fun y : Y => y (i, j)) hp
      let a : E → Fin 4 → ℝ := fun p k => ext (v k) p
      let b : E → Fin 4 → ℝ := fun p l => w l p (i, j)
      let zeroSlots : E → Fin 4 → ℝ := fun _ _ => 0
      have hScalar (k l : Fin 4) : ∀ᵐ p ∂μ,
          θ (U (v k) (w l)) p = a p k * b p l + zeroSlots p k * zeroSlots p l := by
        filter_upwards [(hU (v k) (w l)).1] with p hp
        change (U (v k) (w l)) p (i, j) = ext (v k) p * w l p (i, j) + 0 * 0
        simpa only [mul_zero, add_zero, PiLp.smul_apply, smul_eq_mul] using
          congrArg (fun y : Y => y (i, j)) hp
      have hZero (p : E) : quat (zeroSlots p) = 0 := rfl
      filter_upwards [hLift E (ae μ) θ hAdd hSMul v w a b zeroSlots zeroSlots hScalar]
        with p hp
      change
        slot (L v w) p i j = val v p * slot w p i j + quat (zeroSlots p) * quat (zeroSlots p) ∧
        slot (R v w) p i j = slot w p i j * val v p + quat (zeroSlots p) * quat (zeroSlots p)
        at hp
      simpa only [hZero, zero_mul, add_zero] using hp
    exact eventually_all.mpr (fun i => eventually_all.mpr (hPairwise i))
  obtain ⟨Rot, c, hContinuous, hPositive, hBound, hReadback⟩ :=
    actual_three_component_conjugation_has_exact_ordered_readback_bound_and_continuity L R hActions
  refine ⟨Rot, c, hContinuous, hPositive, hBound, hReadback, ?_⟩
  intro u f h v g hu hf hh
  have hIdentified : h = fun n => Rot (u n, f n) :=
    funext (fun n => (hReadback (u n) (f n) (h n)).2 (hh n))
  rw [hIdentified]
  exact (hContinuous.tendsto (v, g)).comp (hu.prodMk_nhds hf)

end KnotHolonomy.ProofExecution20261113.TheUniformQuaternionGaugeAndStrongTwoFormLimitsDetermineTheSameConjugatedCurvature

