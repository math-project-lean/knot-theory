import KnotHolonomy.ProofExecution20261113.TheActualBallMeanAndGradientDetermineTheWholeClosedSecondJetGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.TheTrueSymmetricSecondDerivativeIdentifiesTheClosedGradientJetsWithExactlyTheCurlKernel
import KnotHolonomy.ProofExecution20261113.TheActualGradientJetControlsItsUniqueMeanZeroPrimitiveOnTheClosedBall
import KnotHolonomy.ProofExecution20261113.TheTrueThreeDimensionalClosedBallCarriesTheHalfExponentOscillationEstimate
import KnotHolonomy.ProofExecution20261113.TheCompactReflectionAndSharpThreeDimensionalExponentControlFirstJetsWithoutBoundaryData
import KnotHolonomy.ProofExecution20261113.AFirstOrderTwoSampleReflectionProducesACompactExtensionOnTheTrueThreeBall
import KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall
import KnotHolonomy.ProofExecution20261113.TheActualReflectedCollarCarriesTheFullInteriorEnergyWithBoundedDistortion
import KnotHolonomy.ProofExecution20261113.TheReflectedExtensionBoundsItsEntireDerivativeEnergyByTheInteriorFirstJet
import KnotHolonomy.ProofExecution20261113.TheDerivedFirstJetEnergyControlsTheHalfHolderModulusIncludingBothBoundaryPoints
import KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
import KnotHolonomy.ProofExecution20261113.TheMeanZeroScalarPotentialIsUniformlyLipschitzInTheActualGradientJet
import KnotHolonomy.ProofExecution20261113.EverySmoothScalarHasItsTrueFixedGradientAndTheSameNormalizedPrimitiveOnTheCompletion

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
open KnotHolonomy.ProofExecution20261113.TheActualBallMeanAndGradientDetermineTheWholeClosedSecondJetGraph
open KnotHolonomy.ProofExecution20261113.TheTrueSymmetricSecondDerivativeIdentifiesTheClosedGradientJetsWithExactlyTheCurlKernel
open KnotHolonomy.ProofExecution20261113.TheActualGradientJetControlsItsUniqueMeanZeroPrimitiveOnTheClosedBall
open KnotHolonomy.ProofExecution20261113.TheTrueThreeDimensionalClosedBallCarriesTheHalfExponentOscillationEstimate
open KnotHolonomy.ProofExecution20261113.TheCompactReflectionAndSharpThreeDimensionalExponentControlFirstJetsWithoutBoundaryData
open KnotHolonomy.ProofExecution20261113.AFirstOrderTwoSampleReflectionProducesACompactExtensionOnTheTrueThreeBall
open KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall
open KnotHolonomy.ProofExecution20261113.TheActualReflectedCollarCarriesTheFullInteriorEnergyWithBoundedDistortion
open KnotHolonomy.ProofExecution20261113.TheReflectedExtensionBoundsItsEntireDerivativeEnergyByTheInteriorFirstJet
open KnotHolonomy.ProofExecution20261113.TheDerivedFirstJetEnergyControlsTheHalfHolderModulusIncludingBothBoundaryPoints
open KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
open KnotHolonomy.ProofExecution20261113.TheMeanZeroScalarPotentialIsUniformlyLipschitzInTheActualGradientJet
open KnotHolonomy.ProofExecution20261113.EverySmoothScalarHasItsTrueFixedGradientAndTheSameNormalizedPrimitiveOnTheCompletion

namespace KnotHolonomy.ProofExecution20261113.TheTrueNeumannProjectionRealizesEachMeanZeroGaugeIncrementWithItsActualContinuousValue

universe u

private theorem projectedPair_bound
    {H X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : H →L[ℝ] X) (R : H →L[ℝ] H) :
    ‖(L.comp R).prod R‖ ≤ (‖L‖ + 1) * ‖R‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) (norm_nonneg R))
  intro z
  change ‖(L (R z), R z)‖ ≤ ((‖L‖ + 1) * ‖R‖) * ‖z‖
  calc
    _ ≤ ‖L (R z)‖ + ‖R z‖ := norm_prod_le_iff.mpr
      ⟨le_add_of_nonneg_right (norm_nonneg _), le_add_of_nonneg_left (norm_nonneg _)⟩
    _ ≤ ‖L‖ * ‖R z‖ + ‖R z‖ := add_le_add (L.le_opNorm (R z)) le_rfl
    _ = (‖L‖ + 1) * ‖R z‖ := by rw [add_mul, one_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (R.le_opNorm z) (by positivity)

theorem the_derivative_of_the_closed_mean_zero_graph_is_the_actual_gradient_projection_space_with_a_linear_inverse :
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
    let K := Metric.closedBall (0 : E) 1
    let P := fun (u : E → ℝ) (x : E) =>
      u x - (μ.real Set.univ)⁻¹ * ∫ y, u y ∂μ
    let X := C(↥K, ℝ)
    let S := {q : X × H | ∃ f : E → ℝ, ContDiff ℝ 2 f ∧
      (∀ x : ↥K, q.1 x = f x.val) ∧ (⇑q.2 =ᵐ[μ] jet (grad f))}
    ∀ (W G : Submodule ℝ H) (R : H →L[ℝ] H) (C : H →L[ℝ] Lp Y 2 μ),
      closure (W : Set H) = closure Z → G ≤ W → (G : Set H) ⊆ A →
      Set.range R = closure (G : Set H) → (∀ x, R (R x) = R x) →
      (∀ z, ⇑(C z) =ᵐ[μ] fun p => sk (z p)) →
      (∀ z ∈ closure (W : Set H), ‖z - R z‖ ^ 2 ≤ (3/4 : ℝ) * ‖C (z - R z)‖ ^ 2) →
      ∀ L : H →L[ℝ] C(↥K, ℝ),
      (∀ z ∈ G, ∀ u : E → ℝ, ContDiff ℝ 2 u → (⇑z =ᵐ[μ] jet (grad u)) →
        ∀ x : ↥K, L z x = P u x.val) →
      ∃ m : X →L[ℝ] ℝ, ‖m‖ ≤ 1 ∧
        (∀ u : X, m u = (μ.real Set.univ)⁻¹ *
          ∫ p, (if h : p ∈ K then u ⟨p,h⟩ else 0) ∂μ) ∧
        (∀ c : ℝ, m (ContinuousMap.const ↥K c) = c) ∧
        (∀ q : X × H, q ∈ closure S ↔
          R q.2 = q.2 ∧ q.1 = L q.2 + ContinuousMap.const ↥K (m q.1)) ∧
        ∃ I₀ : H →L[ℝ] X × H, ‖I₀‖ ≤ (‖L‖ + 1) * ‖R‖ ∧
          (∀ z, I₀ z = (L (R z), R z) ∧ I₀ z ∈ closure S ∧ m (I₀ z).1 = 0) ∧
          (∀ q ∈ closure S, m q.1 = 0 → I₀ q.2 = q) ∧
          (∀ z, ∀ c : ℝ, ∃! q : X × H, q ∈ closure S ∧ q.2 = R z ∧ m q.1 = c) := by
  intro E e V jet B μ H d grad Y sk Z A K P X S W G R C hW hGW hGA hRange hId hC hBound L hLG
  obtain ⟨hClosure, _, _, _, hSmooth⟩ :=
    the_same_neumann_projection_and_compact_primitive_recover_every_true_smooth_gradient_and_normalized_value
      W G R C hW hGW hGA hRange hId hC hBound L hLG
  have hL (u : E → ℝ) (hu : ContDiff ℝ 2 u) (z : H)
      (hz : ⇑z =ᵐ[μ] jet (grad u)) (p : ↥K) : L z p = P u p.val :=
    ((hSmooth u hu).2 z hz).2.2 p
  obtain ⟨m, hNorm, hFormula, hConst, hMeanZero, hGraph, hUnique⟩ :=
    the_normalized_continuous_primitive_and_the_true_ball_mean_determine_the_entire_completed_second_jet
      L hL
  have hRangeA : Set.range R = closure A := hRange.trans hClosure
  have hFixed (z : H) : z ∈ closure A ↔ R z = z := by
    rw [← hRangeA]
    constructor
    · rintro ⟨y, rfl⟩
      exact hId y
    · exact fun h => ⟨z, h⟩
  have hProjected (z : H) : R z ∈ closure A :=
    (hFixed (R z)).mpr (hId z)
  let I₀ : H →L[ℝ] X × H := (L.comp R).prod R
  refine ⟨m, hNorm, hFormula, hConst, ?_, I₀, projectedPair_bound L R, ?_, ?_, ?_⟩
  · intro q
    rw [hGraph, hFixed]
  · intro z
    have hZero := hMeanZero (R z) (hProjected z)
    have hPair : (L (R z), R z) ∈ closure S := by
      apply (hGraph _).mpr
      refine ⟨hProjected z, ?_⟩
      change L (R z) = L (R z) + ContinuousMap.const ↥K (m (L (R z)))
      rw [hZero]
      ext p
      simp
    exact ⟨rfl, hPair, hZero⟩
  · intro q hq hZero
    obtain ⟨hz, hValue⟩ := (hGraph q).mp hq
    change (L (R q.2), R q.2) = q
    rw [(hFixed q.2).mp hz]
    refine Prod.ext ?_ rfl
    rw [hValue, hZero]
    ext p
    simp
  · intro z c
    exact hUnique (R z) (hProjected z) c

end KnotHolonomy.ProofExecution20261113.TheTrueNeumannProjectionRealizesEachMeanZeroGaugeIncrementWithItsActualContinuousValue

