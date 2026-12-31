import KnotHolonomy.ProofExecution20261113.FixedLinearComponentsOfTheActualMatrixDilationPathGiveAContinuousFreeFirstJetCurve
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.TrueThreeDimensionalAffineDilationHasItsSubcriticalCurvatureEnergyAndStrongFirstJet
import KnotHolonomy.ProofExecution20261113.TheOriginalSpatialDilationCommutesWithActualSmoothGaugePullbackAndIsotropy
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
open KnotHolonomy.ProofExecution20261113.FixedLinearComponentsOfTheActualMatrixDilationPathGiveAContinuousFreeFirstJetCurve
open KnotHolonomy.ProofExecution20261113.TrueThreeDimensionalAffineDilationHasItsSubcriticalCurvatureEnergyAndStrongFirstJet
open KnotHolonomy.ProofExecution20261113.TheOriginalSpatialDilationCommutesWithActualSmoothGaugePullbackAndIsotropy
open KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue

namespace KnotHolonomy.ProofExecution20261113.ThePhysicalSmallEnergyDilationPreservesItsFullIsotropyAndLiftsContinuouslyToThreeSobolevJets

universe u

theorem the_isotropy_preserving_physical_dilations_supply_the_full_time_continuous_sobolev_triplet :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let W := E →L[ℝ] Matrix2
    let D := fun (A : E → W) (t : ℝ) (p : E) => t • A (t • p)
    let F := fun (A : E → W) (p : E) (i j : Fin 3) => matrixFormCurvature A p (e i) (e j)
    let energy := fun (A : E → W) (r : ℝ) =>
      ∫ p in Metric.ball (0 : E) r, ‖F A p‖ ^ 2
    let gap := fun (A B : E → W) =>
      ∫ p in Metric.ball (0 : E) 1, ‖A p - B p‖ ^ 2 +
        ‖fderiv ℝ A p - fderiv ℝ B p‖ ^ 2
    ∀ (Γ : Type u) (O : Γ → E ≃ₗᵢ[ℝ] E) (τ : Γ → SU2) (A : E → W),
    ContDiff ℝ 1 A → (∀ p v, A p v ∈ su2) →
    (∀ γ p v, A (O γ p) (O γ v) = (τ γ : Matrix2) * A p v * ((τ γ)⁻¹ : SU2).val) →
    (∀ t : ℝ, (∀ p v, D A t p v ∈ su2) ∧
      ∀ γ p v, D A t (O γ p) (O γ v) =
        (τ γ : Matrix2) * D A t p v * ((τ γ)⁻¹ : SU2).val) ∧
    (D A 0 = 0 ∧ D A 1 = A) ∧
    (∀ t, ContDiff ℝ 1 (D A t)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, energy (D A t) 1 = t * energy A t ∧
      energy (D A t) 1 ≤ t * energy A 1) ∧
    ∀ Φ : Fin 3 → W →L[ℝ] E,
      ∃ x : ℝ → Fin 3 → H, Continuous x ∧ x 0 = 0 ∧
        (∀ t k, ContDiff ℝ 1 (Φ k ∘ D A t) ∧ (⇑(x t k) =ᵐ[μ] jet (Φ k ∘ D A t))) ∧
        ∀ s t k, ‖x s k - x t k‖ ^ 2 ≤ 3 * ‖Φ k‖ ^ 2 * gap (D A s) (D A t) := by
  dsimp only
  intro Γ O τ A hA hSu2 hIsotropy
  obtain ⟨hPhysical, _, hEndpoints, hDilationJet, hEnergy, hGap⟩ :=
    the_three_dimensional_small_energy_path_keeps_the_same_isotropy_and_actual_pullback_gauge
      Γ O τ A hA hSu2 hIsotropy
  have hSpatial (t : ℝ) := (hDilationJet t).1
  refine ⟨hPhysical, hEndpoints, hSpatial, hEnergy, ?_⟩
  intro Φ
  obtain ⟨hMem, hDistance, _⟩ :=
    the_actual_first_jet_in_four_slots_has_the_exact_derivative_distance_and_faithful_value
      1 (by norm_num)
  let a : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix2 :=
    fun t p => t • A (t • p)
  have hComponent (k : Fin 3) :=
    the_actual_first_jet_curve_of_each_linear_matrix_component_is_continuous_with_quantitative_gap
      hMem (fun b c hb hc z w hz hw => (hDistance b c hb hc z w hz hw).1)
      a (Φ k) hEndpoints.1 hSpatial hGap
  choose curve hCurve using hComponent
  refine ⟨fun t k => curve k t, continuous_pi (fun k => (hCurve k).1), ?_, ?_, ?_⟩
  · funext k
    exact (hCurve k).2.1
  · intro t k
    exact (hCurve k).2.2.1 t
  · intro s t k
    exact (hCurve k).2.2.2 s t

end KnotHolonomy.ProofExecution20261113.ThePhysicalSmallEnergyDilationPreservesItsFullIsotropyAndLiftsContinuouslyToThreeSobolevJets

