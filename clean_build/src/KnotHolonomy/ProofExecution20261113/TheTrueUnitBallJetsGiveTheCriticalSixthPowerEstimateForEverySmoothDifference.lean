import KnotHolonomy.ProofExecution20261113.TheCompactReflectionAndSharpThreeDimensionalExponentControlFirstJetsWithoutBoundaryData
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.AFirstOrderTwoSampleReflectionProducesACompactExtensionOnTheTrueThreeBall
import KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall
import KnotHolonomy.ProofExecution20261113.TheActualReflectedCollarCarriesTheFullInteriorEnergyWithBoundedDistortion
import KnotHolonomy.ProofExecution20261113.TheReflectedExtensionBoundsItsEntireDerivativeEnergyByTheInteriorFirstJet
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
open KnotHolonomy.ProofExecution20261113.TheCompactReflectionAndSharpThreeDimensionalExponentControlFirstJetsWithoutBoundaryData
open KnotHolonomy.ProofExecution20261113.AFirstOrderTwoSampleReflectionProducesACompactExtensionOnTheTrueThreeBall
open KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall
open KnotHolonomy.ProofExecution20261113.TheActualReflectedCollarCarriesTheFullInteriorEnergyWithBoundedDistortion
open KnotHolonomy.ProofExecution20261113.TheReflectedExtensionBoundsItsEntireDerivativeEnergyByTheInteriorFirstJet
open KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue

namespace KnotHolonomy.ProofExecution20261113.TheTrueUnitBallJetsGiveTheCriticalSixthPowerEstimateForEverySmoothDifference

universe u

theorem the_original_three_ball_smooth_jet_distance_dominates_the_true_six_norm_of_the_represented_difference :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    ∃ K : ℝ, 0 < K ∧ ∀ b c : E → E, ContDiff ℝ 1 b → ContDiff ℝ 1 c →
      ∀ z w : H, (⇑z =ᵐ[μ] jet b) → (⇑w =ᵐ[μ] jet c) →
        MemLp (fun p => b p - c p) 6 μ ∧
        (eLpNorm (fun p => b p - c p) 6 μ).toReal ≤ K * ‖z - w‖ := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 3)
  obtain ⟨K, hK, estimate⟩ :=
    compact_extension_energy_gives_the_endpoint_vector_sobolev_estimate_with_every_actual_derivative_slot
      E (the_compact_extension_on_the_actual_three_ball_has_its_full_derivative_energy_controlled_uniformly E)
  obtain ⟨_, jetDistance, _⟩ :=
    the_actual_first_jet_in_four_slots_has_the_exact_derivative_distance_and_faithful_value
      1 (by norm_num)
  refine ⟨K, hK, ?_⟩
  intro b c hb hc z w hz hw
  obtain ⟨hLp, hEstimate⟩ := estimate (fun p => b p - c p) (hb.sub hc)
  have hDistance := (jetDistance b c hb hc z w hz hw).1
  have hSqrt : Real.sqrt
      (∫ p in Metric.ball (0 : E) 1, ‖b p - c p‖ ^ 2 +
        ∑ i : Fin 3,
          ‖fderiv ℝ (fun q => b q - c q) p (EuclideanSpace.single i (1 : ℝ))‖ ^ 2) =
        ‖z - w‖ := by
    calc
      _ = Real.sqrt (‖z - w‖ ^ 2) := congrArg Real.sqrt hDistance.symm
      _ = _ := Real.sqrt_sq (norm_nonneg _)
  exact ⟨hLp, hEstimate.trans (le_of_eq (congrArg (K * ·) hSqrt))⟩

end KnotHolonomy.ProofExecution20261113.TheTrueUnitBallJetsGiveTheCriticalSixthPowerEstimateForEverySmoothDifference
