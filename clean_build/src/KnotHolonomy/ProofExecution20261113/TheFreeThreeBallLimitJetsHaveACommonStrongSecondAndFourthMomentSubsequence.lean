import KnotHolonomy.ProofExecution20261113.UniformSixNormAndActualOneNormConvergenceControlTheSecondAndFourthMoments
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.TheInteriorAveragesGiveAnActualTotallyBoundedOneNormFamilyOnTheThreeBall
import KnotHolonomy.ProofExecution20261113.TheInteriorAverageOnTheThreeBallHasItsTrueFirstDerivativeTranslationError
import KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
import KnotHolonomy.ProofExecution20261113.BoundedFirstJetsHaveOneUniformInteriorApproximationInTheActualOneNorm
import KnotHolonomy.ProofExecution20261113.EverySequenceOfLimitUnitJetsHasAStrongSubsequenceInItsTrueValueSlot
import KnotHolonomy.ProofExecution20261113.TheRepresentedSixNormBoundGivesTheCanonicalLinearReadingOnTheWholeJetClosure
import KnotHolonomy.ProofExecution20261113.TheCompactReflectionAndSharpThreeDimensionalExponentControlFirstJetsWithoutBoundaryData
import KnotHolonomy.ProofExecution20261113.AFirstOrderTwoSampleReflectionProducesACompactExtensionOnTheTrueThreeBall
import KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall
import KnotHolonomy.ProofExecution20261113.TheActualReflectedCollarCarriesTheFullInteriorEnergyWithBoundedDistortion
import KnotHolonomy.ProofExecution20261113.TheReflectedExtensionBoundsItsEntireDerivativeEnergyByTheInteriorFirstJet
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
open KnotHolonomy.ProofExecution20261113.UniformSixNormAndActualOneNormConvergenceControlTheSecondAndFourthMoments
open KnotHolonomy.ProofExecution20261113.TheInteriorAveragesGiveAnActualTotallyBoundedOneNormFamilyOnTheThreeBall
open KnotHolonomy.ProofExecution20261113.TheInteriorAverageOnTheThreeBallHasItsTrueFirstDerivativeTranslationError
open KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
open KnotHolonomy.ProofExecution20261113.BoundedFirstJetsHaveOneUniformInteriorApproximationInTheActualOneNorm
open KnotHolonomy.ProofExecution20261113.EverySequenceOfLimitUnitJetsHasAStrongSubsequenceInItsTrueValueSlot
open KnotHolonomy.ProofExecution20261113.TheRepresentedSixNormBoundGivesTheCanonicalLinearReadingOnTheWholeJetClosure
open KnotHolonomy.ProofExecution20261113.TheCompactReflectionAndSharpThreeDimensionalExponentControlFirstJetsWithoutBoundaryData
open KnotHolonomy.ProofExecution20261113.AFirstOrderTwoSampleReflectionProducesACompactExtensionOnTheTrueThreeBall
open KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall
open KnotHolonomy.ProofExecution20261113.TheActualReflectedCollarCarriesTheFullInteriorEnergyWithBoundedDistortion
open KnotHolonomy.ProofExecution20261113.TheReflectedExtensionBoundsItsEntireDerivativeEnergyByTheInteriorFirstJet
open KnotHolonomy.ProofExecution20261113.TheTrueUnitBallJetsGiveTheCriticalSixthPowerEstimateForEverySmoothDifference
open KnotHolonomy.ProofExecution20261113.OnTheUnitBallEverySmoothJetSubspaceHasItsTrueSixthPowerLimitReading

namespace KnotHolonomy.ProofExecution20261113.TheFreeThreeBallLimitJetsHaveACommonStrongSecondAndFourthMomentSubsequence

universe u

theorem the_original_value_slot_of_every_limit_jet_family_has_common_strong_two_and_four_convergence :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    ∀ W : Submodule ℝ H,
      (∀ z ∈ W, ∃ b : E → E, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ] jet b)) →
      ∀ x : ℕ → H, (∀ j, x j ∈ closure (W : Set H) ∧ ‖x j‖ < 1) →
      ∃ (φ : ℕ → ℕ) (v : Lp E 1 μ), StrictMono φ ∧ MemLp (⇑v) 6 μ ∧
      (∀ j, MemLp (fun p => x (φ j) p 0 - v p) 2 μ ∧ MemLp (fun p => x (φ j) p 0 - v p) 4 μ) ∧
      Tendsto (fun j => ∫ p, ‖x (φ j) p 0 - v p‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ p, ‖x (φ j) p 0 - v p‖ ^ 4 ∂μ) atTop (𝓝 0) := by
  dsimp only
  intro W hSmooth x hx
  let E := EuclideanSpace ℝ (Fin 3)
  let V := PiLp 2 (fun _ : Fin 4 => E)
  let B := Metric.ball (0 : E) 1
  let μ := (volume : Measure E).restrict B
  let H := Lp V 2 μ
  let D := {z : H | ‖z‖ ≤ 1 ∧ ∃ b : E → E, ContDiff ℝ 1 b ∧
    (⇑z =ᵐ[μ] fun p =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (EuclideanSpace.single i (1 : ℝ)))) : V))}
  have hClosedUnit (j : ℕ) : x j ∈ closure D := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let r := min ε (1 - ‖x j‖)
    have hr : 0 < r := lt_min hε (sub_pos.mpr (hx j).2)
    obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp (hx j).1 r hr
    have hzDist : dist z (x j) < 1 - ‖x j‖ := by
      rw [dist_comm]
      exact hdist.trans_le (min_le_right _ _)
    have hzNorm : ‖z‖ ≤ 1 := by
      calc
        ‖z‖ ≤ ‖z - x j‖ + ‖x j‖ := by
          simpa only [sub_add_cancel] using norm_add_le (z - x j) (x j)
        _ ≤ 1 := by
          rw [dist_eq_norm] at hzDist
          linarith
    exact ⟨z, ⟨hzNorm, hSmooth z hz⟩, hdist.trans_le (min_le_left _ _)⟩
  obtain ⟨φ, v, hφ, hOne⟩ :=
    the_value_slots_of_the_full_closed_first_jet_unit_family_admit_a_true_strong_one_norm_subsequence
      x hClosedUnit
  let : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top (μ := (volume : Measure E))⟩
  obtain ⟨K, hK, J, hJ, hValue, _, _⟩ :=
    on_the_true_three_ball_the_value_slot_of_each_limit_jet_has_its_canonical_six_norm_reading
      W hSmooth
  let f : ℕ → E → E := fun j p => x (φ j) p 0
  have hReading (j : ℕ) : (⇑(J (x (φ j))) : E → E) =ᵐ[μ] f j :=
    hValue (x (φ j)) (hx (φ j)).1
  have hBound (j : ℕ) : MemLp (f j) 6 μ ∧ (eLpNorm (f j) 6 μ).toReal ≤ K := by
    refine ⟨(memLp_congr_ae (hReading j)).1 (Lp.memLp (J (x (φ j)))), ?_⟩
    calc
      (eLpNorm (f j) 6 μ).toReal = ‖J (x (φ j))‖ := by
        rw [eLpNorm_congr_ae (hReading j).symm, Lp.norm_def]
      _ ≤ ‖J‖ * ‖x (φ j)‖ := J.le_opNorm _
      _ ≤ ‖J‖ := mul_le_of_le_one_right (norm_nonneg _) (hx (φ j)).2.le
      _ ≤ K := hJ
  obtain ⟨hv, _, hMem, hTwo, hFour⟩ :=
    strong_one_norm_convergence_and_a_uniform_six_norm_bound_preserve_the_limit_and_force_both_strong_moments
      E E μ f v K hK.le hBound hOne
  exact ⟨φ, v, hφ, hv, hMem, hTwo, hFour⟩

end KnotHolonomy.ProofExecution20261113.TheFreeThreeBallLimitJetsHaveACommonStrongSecondAndFourthMomentSubsequence
