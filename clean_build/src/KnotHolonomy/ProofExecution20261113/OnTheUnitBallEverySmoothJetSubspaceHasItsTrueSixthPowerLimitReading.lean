import KnotHolonomy.ProofExecution20261113.TheRepresentedSixNormBoundGivesTheCanonicalLinearReadingOnTheWholeJetClosure
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.TheCompactReflectionAndSharpThreeDimensionalExponentControlFirstJetsWithoutBoundaryData
import KnotHolonomy.ProofExecution20261113.AFirstOrderTwoSampleReflectionProducesACompactExtensionOnTheTrueThreeBall
import KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall
import KnotHolonomy.ProofExecution20261113.TheActualReflectedCollarCarriesTheFullInteriorEnergyWithBoundedDistortion
import KnotHolonomy.ProofExecution20261113.TheReflectedExtensionBoundsItsEntireDerivativeEnergyByTheInteriorFirstJet
import KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
import KnotHolonomy.ProofExecution20261113.TheTrueUnitBallJetsGiveTheCriticalSixthPowerEstimateForEverySmoothDifference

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
open KnotHolonomy.ProofExecution20261113.TheRepresentedSixNormBoundGivesTheCanonicalLinearReadingOnTheWholeJetClosure
open KnotHolonomy.ProofExecution20261113.TheCompactReflectionAndSharpThreeDimensionalExponentControlFirstJetsWithoutBoundaryData
open KnotHolonomy.ProofExecution20261113.AFirstOrderTwoSampleReflectionProducesACompactExtensionOnTheTrueThreeBall
open KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall
open KnotHolonomy.ProofExecution20261113.TheActualReflectedCollarCarriesTheFullInteriorEnergyWithBoundedDistortion
open KnotHolonomy.ProofExecution20261113.TheReflectedExtensionBoundsItsEntireDerivativeEnergyByTheInteriorFirstJet
open KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
open KnotHolonomy.ProofExecution20261113.TheTrueUnitBallJetsGiveTheCriticalSixthPowerEstimateForEverySmoothDifference

namespace KnotHolonomy.ProofExecution20261113.OnTheUnitBallEverySmoothJetSubspaceHasItsTrueSixthPowerLimitReading

universe u

theorem on_the_true_three_ball_the_value_slot_of_each_limit_jet_has_its_canonical_six_norm_reading :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    letI : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩
    ∀ W : Submodule ℝ H,
      (∀ z ∈ W, ∃ b : E → E, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ] jet b)) →
      ∃ K : ℝ, 0 < K ∧
      ∃ J : H →L[ℝ] Lp E 6 μ, ‖J‖ ≤ K ∧
        (∀ z ∈ closure (W : Set H), ⇑(J z) =ᵐ[μ] (fun p => z p 0)) ∧
        (∀ z ∈ Wᗮ, J z = 0) ∧
        (∀ J' : H →L[ℝ] Lp E 6 μ,
          (∀ z ∈ closure (W : Set H), ⇑(J' z) =ᵐ[μ] (fun p => z p 0)) →
          (∀ z ∈ Wᗮ, J' z = 0) → J' = J) := by
  intro E e V jet B μ H W hW
  let R : V →L[ℝ] E := PiLp.proj 2 (fun _ : Fin 4 => E) 0
  obtain ⟨K, hK, hEstimate⟩ :=
    the_original_three_ball_smooth_jet_distance_dominates_the_true_six_norm_of_the_represented_difference
  obtain ⟨hJetMem, _, _⟩ :=
    the_actual_first_jet_in_four_slots_has_the_exact_derivative_distance_and_faithful_value
      1 (by norm_num)
  have hZeroSmooth : ContDiff ℝ 1 (0 : E → E) := contDiff_const
  have hJetZero (p : E) : jet (0 : E → E) p = 0 := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change fderiv ℝ (fun _ : E => (0 : E)) p (e j) = 0
      simp
  have hZeroMem : MemLp (jet (0 : E → E)) 2 μ := hJetMem 0 hZeroSmooth
  have hZeroLp : hZeroMem.toLp (jet 0) = (0 : H) := by
    apply Lp.ext
    filter_upwards [hZeroMem.coeFn_toLp, Lp.coeFn_zero V 2 μ] with p hp hq
    exact hp.trans ((hJetZero p).trans hq.symm)
  have hZeroRep : ⇑(0 : H) =ᵐ[μ] jet (0 : E → E) := by
    rw [← hZeroLp]
    exact hZeroMem.coeFn_toLp
  have hWBound (z : H) (hz : z ∈ W) :
      MemLp (fun p => R (z p)) 6 μ ∧
        (eLpNorm (fun p => R (z p)) 6 μ).toReal ≤ K * ‖z‖ := by
    obtain ⟨b, hb, hRep⟩ := hW z hz
    obtain ⟨hMem, hBound⟩ := hEstimate b 0 hb hZeroSmooth z 0 hRep hZeroRep
    have hValue : (fun p => R (z p)) =ᵐ[μ] (fun p => b p - (0 : E → E) p) := by
      filter_upwards [hRep] with p hp
      change z p 0 = _
      rw [hp]
      exact (sub_zero (b p)).symm
    refine ⟨(memLp_congr_ae hValue).2 hMem, ?_⟩
    rw [eLpNorm_congr_ae hValue]
    simpa only [sub_zero] using hBound
  refine ⟨K, hK, ?_⟩
  exact the_determined_sixth_power_reading_extends_to_all_limit_jets_with_its_original_bound
    E V E μ W R K hK hWBound

end KnotHolonomy.ProofExecution20261113.OnTheUnitBallEverySmoothJetSubspaceHasItsTrueSixthPowerLimitReading

