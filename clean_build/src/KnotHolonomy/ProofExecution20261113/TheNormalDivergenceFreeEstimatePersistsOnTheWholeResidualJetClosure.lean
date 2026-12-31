import KnotHolonomy.ProofExecution20261113.ActualTraceAndSkewOnFirstJetsAreContinuousAndTheResidualDivCurlBoundIsClosed
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.TheActualThreeBallWeitzenbockFieldHasItsSignedDivergenceAndBoundarySquare
import KnotHolonomy.ProofExecution20261113.ActualThreeBallDivergenceReadsTheSignOfTheNormalFlux
import KnotHolonomy.ProofExecution20261113.ThreeBallBoundarySquaresHaveTheirActualVolumeIdentityAndCoerciveBound
import KnotHolonomy.ProofExecution20261113.NormalZeroThreeBallFieldsHaveTheTrueCoerciveDivCurlEstimateWithoutAnAssumedGap
import KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue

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
open KnotHolonomy.ProofExecution20261113.ActualTraceAndSkewOnFirstJetsAreContinuousAndTheResidualDivCurlBoundIsClosed
open KnotHolonomy.ProofExecution20261113.TheActualThreeBallWeitzenbockFieldHasItsSignedDivergenceAndBoundarySquare
open KnotHolonomy.ProofExecution20261113.ActualThreeBallDivergenceReadsTheSignOfTheNormalFlux
open KnotHolonomy.ProofExecution20261113.ThreeBallBoundarySquaresHaveTheirActualVolumeIdentityAndCoerciveBound
open KnotHolonomy.ProofExecution20261113.NormalZeroThreeBallFieldsHaveTheTrueCoerciveDivCurlEstimateWithoutAnAssumedGap
open KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue

namespace KnotHolonomy.ProofExecution20261113.TheNormalDivergenceFreeEstimatePersistsOnTheWholeResidualJetClosure

universe u

local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Jet" => PiLp 2 (fun _ : Fin 4 => Space)
local notation "Skew" => EuclideanSpace ℝ (Fin 3 × Fin 3)
local notation "Ball" => Metric.ball (0 : Space) 1
local notation "BallMeasure" => (Measure.restrict (volume : Measure Space) Ball)
local notation "JetL2" => Lp Jet 2 BallMeasure
local notation "axis" => (fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ))

local notation "firstJet" => (fun (b : Space → Space) (p : Space) =>
  (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => Space)
    (b p) (fun i => fderiv ℝ b p (axis i))) : Jet))

local notation "traceValue" => (fun v : Jet => ∑ i : Fin 3, v (Fin.succ i) i)

local notation "skewSquare" => (fun v : Jet =>
  ∑ i : Fin 3, ∑ j : Fin 3, (v (Fin.succ i) j - v (Fin.succ j) i) ^ 2)

local notation "divValue" => (fun (a : Space → Space) (p : Space) =>
  ∑ i : Fin 3, ⟪axis i, fderiv ℝ a p (axis i)⟫_ℝ)

local notation "gradientSquare" => (fun (a : Space → Space) (p : Space) =>
  ∑ i : Fin 3, ‖fderiv ℝ a p (axis i)‖ ^ 2)

private theorem derivativeSlot (a : Space → Space) (p : Space) (i j : Fin 3) :
    firstJet a p i.succ j = ⟪axis j, fderiv ℝ a p (axis i)⟫_ℝ := by
  change (fderiv ℝ a p (axis i)) j = ⟪axis j, fderiv ℝ a p (axis i)⟫_ℝ
  simp [EuclideanSpace.inner_single_left]

private theorem smoothJetNorm {a : Space → Space} {z : JetL2}
    (ha : ContDiff ℝ 2 a) (hz : ⇑z =ᵐ[BallMeasure] firstJet a) :
    ‖z‖ ^ 2 = ∫ p, ‖a p‖ ^ 2 + gradientSquare a p ∂BallMeasure := by
  have ha₁ : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have hz₀ : ⇑(0 : JetL2) =ᵐ[BallMeasure] firstJet (0 : Space → Space) := by
    apply (Lp.coeFn_zero Jet 2 BallMeasure).trans
    apply Eventually.of_forall
    intro p
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change (0 : Space) = fderiv ℝ (fun _ : Space => (0 : Space)) p (axis j)
      simp
  have h := (the_actual_first_jet_in_four_slots_has_the_exact_derivative_distance_and_faithful_value
    1 (by norm_num)).2.1 a (0 : Space → Space) ha₁ contDiff_const z 0 hz hz₀
  simpa only [sub_zero, Pi.zero_apply] using h.1

private theorem smoothJetDivCurl {a : Space → Space} {z : JetL2}
    {D : JetL2 →L[ℝ] Lp ℝ 2 BallMeasure} {C : JetL2 →L[ℝ] Lp Skew 2 BallMeasure}
    (ha : ContDiff ℝ 2 a) (hDiv : ∀ p ∈ Ball, divValue a p = 0)
    (hTan : ∀ p, ‖p‖ = 1 → ⟪p, a p⟫_ℝ = 0)
    (hz : ⇑z =ᵐ[BallMeasure] firstJet a)
    (hDAe : ⇑(D z) =ᵐ[BallMeasure] fun p => traceValue (z p))
    (hCSq : ‖C z‖ ^ 2 = ∫ p, skewSquare (z p) ∂BallMeasure) :
    D z = 0 ∧ ‖z‖ ^ 2 ≤ (3/4 : ℝ) * ‖C z‖ ^ 2 := by
  have hBall : ∀ᵐ p ∂BallMeasure, p ∈ Ball := ae_restrict_mem Metric.isOpen_ball.measurableSet
  constructor
  · apply Lp.ext
    filter_upwards [hDAe, hz, hBall, Lp.coeFn_zero ℝ 2 BallMeasure] with p hDp hzp hp h0
    calc
      (D z) p = traceValue (z p) := hDp
      _ = divValue a p := by
        rw [hzp]
        exact Finset.sum_congr rfl (fun i _ => derivativeSlot a p i i)
      _ = 0 := hDiv p hp
      _ = (0 : Lp ℝ 2 BallMeasure) p := h0.symm
  · let energy (p : Space) := (divValue a p)^2 + (1/2 : ℝ) *
      ∑ i : Fin 3, ∑ j : Fin 3, (⟪axis j, fderiv ℝ a p (axis i)⟫_ℝ -
        ⟪axis i, fderiv ℝ a p (axis j)⟫_ℝ)^2
    have hEnergy :
        (∫ p, energy p ∂BallMeasure) =
          (1/2 : ℝ) * ∫ p, skewSquare (z p) ∂BallMeasure := by
      calc
        (∫ p, energy p ∂BallMeasure) = ∫ p, (1/2 : ℝ) * skewSquare (z p) ∂BallMeasure := by
          apply integral_congr_ae
          filter_upwards [hz, hBall] with p hzp hp
          simp only [energy, hDiv p hp, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, hzp]
          refine congrArg (fun x : ℝ => (1/2 : ℝ) * x) ?_
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          exact congrArg₂ (fun x y : ℝ => (x - y) ^ 2)
            (derivativeSlot a p i j).symm (derivativeSlot a p j i).symm
        _ = _ := integral_const_mul _ _
    have hEstimate :
        (∫ p, ‖a p‖ ^ 2 + gradientSquare a p ∂BallMeasure) ≤
          (3/2 : ℝ) * ∫ p, energy p ∂BallMeasure :=
      (the_absolute_boundary_on_the_true_three_ball_controls_the_full_first_jet_by_div_and_curl
        a ha hTan).2.2.2.2
    calc
      ‖z‖ ^ 2 = ∫ p, ‖a p‖ ^ 2 + gradientSquare a p ∂BallMeasure := smoothJetNorm ha hz
      _ ≤ (3/2 : ℝ) * ∫ p, energy p ∂BallMeasure := hEstimate
      _ = (3/4 : ℝ) * ‖C z‖ ^ 2 := by rw [hEnergy, ← hCSq]; ring

theorem the_true_tangent_divergence_free_residual_bound_survives_closure_with_its_full_three_quarters_constant :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let Y := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let tr := fun (v : V) => ∑ i : Fin 3, v i.succ i
    let sk := fun (v : V) => (WithLp.toLp 2
      (fun ij : Fin 3 × Fin 3 => v ij.1.succ ij.2 - v ij.2.succ ij.1) : Y)
    ∀ (W : Submodule ℝ H) (R : H →L[ℝ] H),
      (∀ z ∈ W, ∃ a : E → E, ContDiff ℝ 2 a ∧
        (∀ p ∈ B, ∑ i, ⟪e i, fderiv ℝ a p (e i)⟫_ℝ = 0) ∧
        (∀ p, ‖p‖ = 1 → ⟪p, a p⟫_ℝ = 0) ∧ (⇑(z - R z) =ᵐ[μ] jet a)) →
    ∃ (D : H →L[ℝ] Lp ℝ 2 μ) (C : H →L[ℝ] Lp Y 2 μ),
      (∀ z, (⇑(D z) =ᵐ[μ] fun p => tr (z p)) ∧ (⇑(C z) =ᵐ[μ] fun p => sk (z p)) ∧
        ‖D z‖ ^ 2 = (∫ p, (tr (z p)) ^ 2 ∂μ) ∧
        ‖C z‖ ^ 2 = (∫ p, ∑ i : Fin 3, ∑ j : Fin 3, (z p i.succ j - z p j.succ i)^2 ∂μ)) ∧
      (∀ z ∈ closure (W : Set H), D (z - R z) = 0 ∧
        ‖z - R z‖ ^ 2 ≤ (3/4 : ℝ) * ‖C (z - R z)‖ ^ 2) ∧
      (∀ x ∈ closure (W : Set H), ∀ y ∈ closure (W : Set H), R x = R y →
        D x = D y ∧ ‖x - y‖ ^ 2 ≤ (3/4 : ℝ) * ‖C x - C y‖ ^ 2) := by
  dsimp only
  intro W R hSmooth
  obtain ⟨D, C, hReadout, hClosed⟩ :=
    trace_and_skew_act_continuously_on_the_entire_jet_and_the_exact_residual_estimate_is_closed W R
  refine ⟨D, C, hReadout, hClosed ?_⟩
  intro z hz
  obtain ⟨a, ha, hDiv, hTan, hJet⟩ := hSmooth z hz
  exact smoothJetDivCurl ha hDiv hTan hJet (hReadout (z - R z)).1
    (hReadout (z - R z)).2.2.2

end KnotHolonomy.ProofExecution20261113.TheNormalDivergenceFreeEstimatePersistsOnTheWholeResidualJetClosure
