import KnotHolonomy.ProofExecution20261113.ActualContinuousValuesAndSixthPowerGradientSlotsGiveAFirstJetMultiplier
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.TheRepresentedSixNormBoundGivesTheCanonicalLinearReadingOnTheWholeJetClosure
import KnotHolonomy.ProofExecution20261113.TheCompactReflectionAndSharpThreeDimensionalExponentControlFirstJetsWithoutBoundaryData
import KnotHolonomy.ProofExecution20261113.AFirstOrderTwoSampleReflectionProducesACompactExtensionOnTheTrueThreeBall
import KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall
import KnotHolonomy.ProofExecution20261113.TheActualReflectedCollarCarriesTheFullInteriorEnergyWithBoundedDistortion
import KnotHolonomy.ProofExecution20261113.TheReflectedExtensionBoundsItsEntireDerivativeEnergyByTheInteriorFirstJet
import KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
import KnotHolonomy.ProofExecution20261113.TheTrueUnitBallJetsGiveTheCriticalSixthPowerEstimateForEverySmoothDifference
import KnotHolonomy.ProofExecution20261113.OnTheUnitBallEverySmoothJetSubspaceHasItsTrueSixthPowerLimitReading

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
open KnotHolonomy.ProofExecution20261113.ActualContinuousValuesAndSixthPowerGradientSlotsGiveAFirstJetMultiplier
open KnotHolonomy.ProofExecution20261113.TheRepresentedSixNormBoundGivesTheCanonicalLinearReadingOnTheWholeJetClosure
open KnotHolonomy.ProofExecution20261113.TheCompactReflectionAndSharpThreeDimensionalExponentControlFirstJetsWithoutBoundaryData
open KnotHolonomy.ProofExecution20261113.AFirstOrderTwoSampleReflectionProducesACompactExtensionOnTheTrueThreeBall
open KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall
open KnotHolonomy.ProofExecution20261113.TheActualReflectedCollarCarriesTheFullInteriorEnergyWithBoundedDistortion
open KnotHolonomy.ProofExecution20261113.TheReflectedExtensionBoundsItsEntireDerivativeEnergyByTheInteriorFirstJet
open KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
open KnotHolonomy.ProofExecution20261113.TheTrueUnitBallJetsGiveTheCriticalSixthPowerEstimateForEverySmoothDifference
open KnotHolonomy.ProofExecution20261113.OnTheUnitBallEverySmoothJetSubspaceHasItsTrueSixthPowerLimitReading

namespace KnotHolonomy.ProofExecution20261113.TheScalarGaugeActionMultipliesTheOriginalFirstJetWithItsTrueLeibnizRule

universe u

theorem the_actual_twice_differentiable_scalar_times_a_free_first_jet_is_realized_by_the_same_leibniz_operator :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let K := Metric.closedBall (0 : E) 1
    let X := C(↥K, ℝ)
    letI : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩
    let ext := fun (u : X) (x : E) => if h : x ∈ K then u ⟨x, h⟩ else 0
    let cross := fun (g b : E) => (WithLp.toLp 2
      (Fin.cases (motive := fun _ : Fin 4 => E) 0 (fun i => g i • b)) : V)
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    let grad := fun (f : E → ℝ) (p : E) =>
      (WithLp.toLp 2 (fun i : Fin 3 => d i f p) : E)
    ∀ W : Submodule ℝ H,
      (∀ z ∈ W, ∃ b : E → E, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ] jet b)) →
      ∃ (J : H →L[ℝ] Lp E 6 μ) (c : ℝ) (M : X × H →L[ℝ] H →L[ℝ] H), 0 < c ∧
      (∀ z ∈ closure (W : Set H), ⇑(J z) =ᵐ[μ] fun p => z p 0) ∧
      (∀ (u : X) (z w : H), ⇑(M (u,z) w) =ᵐ[μ] fun p =>
        ext u p • w p + cross (J z p) (J w p)) ∧
      (∀ (u : X) (z w : H), ‖M (u,z) w‖ ≤
        (‖u‖ + c * ‖J z‖ * ‖J‖) * ‖w‖) ∧
      (∀ (a : ℝ) (w : H), M (ContinuousMap.const ↥K a, 0) w = a • w) ∧
      ∀ (u : X) (z w : H), z ∈ closure (W : Set H) → w ∈ closure (W : Set H) →
        ∀ (f : E → ℝ) (b : E → E), ContDiff ℝ 2 f → ContDiff ℝ 1 b →
        (∀ p : ↥K, u p = f p.val) → (⇑z =ᵐ[μ] jet (grad f)) → (⇑w =ᵐ[μ] jet b) →
          let a := fun p => f p • b p
          ContDiff ℝ 1 a ∧ MemLp (jet a) 2 μ ∧ (⇑(M (u,z) w) =ᵐ[μ] jet a) := by
  intro E e V jet B μ H K X ext cross d grad W hW
  obtain ⟨_, _, J, _, hJ, _, _⟩ :=
    on_the_true_three_ball_the_value_slot_of_each_limit_jet_has_its_canonical_six_norm_reading W hW
  obtain ⟨c, M, hc, hM, hbound, hconst⟩ :=
    the_continuous_value_and_two_six_norm_slots_define_one_bounded_first_jet_multiplier J
  refine ⟨J, c, M, hc, hJ, hM, hbound, hconst, ?_⟩
  intro u z w hz hw f b hf hb hu hzrep hwrep
  dsimp only
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hprod : ContDiff ℝ 1 (fun p => f p • b p) := hf₁.smul hb
  refine ⟨hprod,
    (the_actual_first_jet_in_four_slots_has_the_exact_derivative_distance_and_faithful_value
      1 (by norm_num)).1 _ hprod, ?_⟩
  have hball : ∀ᵐ p ∂μ, p ∈ B := ae_restrict_mem Metric.isOpen_ball.measurableSet
  filter_upwards [hM u z w, hJ z hz, hJ w hw, hzrep, hwrep, hball] with
    p hMp hJz hJw hzp hwp hp
  have hpK : p ∈ K := Metric.ball_subset_closedBall hp
  have hvalue : ext u p = f p := by
    simpa only [ext, dite_eq_left hpK] using hu ⟨p, hpK⟩
  have hgrad : J z p = grad f p := by
    calc
      J z p = z p 0 := hJz
      _ = jet (grad f) p 0 := congrArg (fun v : V => v 0) hzp
      _ = grad f p := rfl
  have hfield : J w p = b p := by
    calc
      J w p = w p 0 := hJw
      _ = jet b p 0 := congrArg (fun v : V => v 0) hwp
      _ = b p := rfl
  change M (u, z) w p = jet (fun x => f x • b x) p
  rw [hMp]
  change ext u p • w p + cross (J z p) (J w p) = jet (fun x => f x • b x) p
  rw [hvalue, hgrad, hfield, hwp]
  have hdf : DifferentiableAt ℝ f p := (hf₁.differentiable (by norm_num)) p
  have hdb : DifferentiableAt ℝ b p := (hb.differentiable (by norm_num)) p
  have hderiv : fderiv ℝ (fun x => f x • b x) p =
      f p • fderiv ℝ b p + (fderiv ℝ f p).smulRight (b p) :=
    fderiv_smul hdf hdb
  apply PiLp.ext
  intro i
  cases i using Fin.cases with
  | zero =>
      change f p • b p + 0 = f p • b p
      exact add_zero _
  | succ i =>
      change f p • fderiv ℝ b p (e i) + fderiv ℝ f p (e i) • b p =
        fderiv ℝ (fun x => f x • b x) p (e i)
      exact congrArg (fun D : E →L[ℝ] E => D (e i)) hderiv.symm


end KnotHolonomy.ProofExecution20261113.TheScalarGaugeActionMultipliesTheOriginalFirstJetWithItsTrueLeibnizRule
