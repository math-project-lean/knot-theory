import KnotHolonomy.ProofExecution20261113.TheTrueSymmetricSecondDerivativeIdentifiesTheClosedGradientJetsWithExactlyTheCurlKernel
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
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

namespace KnotHolonomy.ProofExecution20261113.EverySmoothScalarHasItsTrueFixedGradientAndTheSameNormalizedPrimitiveOnTheCompletion

universe u


private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Jet := PiLp 2 (fun _ : Fin 4 => Space)
private abbrev ballMeasure := (volume : Measure Space).restrict (Metric.ball 0 1)
private abbrev JetL2 := Lp Jet 2 ballMeasure
private abbrev ClosedBall := Metric.closedBall (0 : Space) 1

private def axis (i : Fin 3) : Space :=
  EuclideanSpace.single i (1 : ℝ)

private def gradient (u : Space → ℝ) (p : Space) : Space :=
  WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ u p (axis i))

private def firstJet (b : Space → Space) (p : Space) : Jet :=
  WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => Space)
    (b p) (fun i => fderiv ℝ b p (axis i)))

private def normalized (u : Space → ℝ) (x : Space) : ℝ :=
  u x - (ballMeasure.real Set.univ)⁻¹ * ∫ y, u y ∂ballMeasure

private theorem primitive_agrees_on_limit
    (G : Submodule ℝ JetL2) (L : JetL2 →L[ℝ] C(↥ClosedBall, ℝ))
    (hRepresent : ∀ z ∈ G, ∃ u : Space → ℝ, ContDiff ℝ 2 u ∧
      (⇑z =ᵐ[ballMeasure] firstJet (gradient u)))
    (hL : ∀ z ∈ G, ∀ u : Space → ℝ, ContDiff ℝ 2 u →
      (⇑z =ᵐ[ballMeasure] firstJet (gradient u)) → ∀ x : ↥ClosedBall, L z x = normalized u x.val)
    {u : Space → ℝ} (hu : ContDiff ℝ 2 u) {z : JetL2}
    (hRep : ⇑z =ᵐ[ballMeasure] firstJet (gradient u)) (hz : z ∈ closure (G : Set JetL2)) :
    ∀ x : ↥ClosedBall, L z x = normalized u x.val := by
  obtain ⟨M, _, _, hBound⟩ :=
    the_true_mean_zero_potentials_have_one_half_holder_and_difference_bound_in_the_gradient_jet_norm
  obtain ⟨g, hg, hLim⟩ := mem_closure_iff_seq_limit.mp hz
  choose v hv hvRep using fun n : ℕ => hRepresent (g n) (hg n)
  intro x
  have hMaps : Tendsto (fun n : ℕ => L (g n)) atTop (𝓝 (L z)) :=
    L.continuous.continuousAt.tendsto.comp hLim
  have hValues : Tendsto (fun n : ℕ => L (g n) x) atTop (𝓝 (L z x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (L (g n) - L z).norm_coe_le_norm x)
      (tendsto_iff_norm_sub_tendsto_zero.mp hMaps)
  have hPointwise (n : ℕ) :
      ‖L (g n) x - normalized u x.val‖ ≤ 2 * M * ‖g n - z‖ := by
    have h := (hBound (v n) u (hv n) hu (g n) z (hvRep n) hRep).1 x.val x.property
    rw [hL (g n) (hg n) (v n) (hv n) (hvRep n) x]
    exact h
  have hLeft : Tendsto (fun n : ℕ => ‖L (g n) x - normalized u x.val‖) atTop
      (𝓝 ‖L z x - normalized u x.val‖) :=
    (hValues.sub tendsto_const_nhds).norm
  have hRight : Tendsto (fun n : ℕ => 2 * M * ‖g n - z‖) atTop
      (𝓝 (2 * M * ‖z - z‖)) :=
    tendsto_const_nhds.mul (hLim.sub tendsto_const_nhds).norm
  have hNorm : ‖L z x - normalized u x.val‖ ≤ 0 := by
    simpa using le_of_tendsto_of_tendsto hLeft hRight (Eventually.of_forall hPointwise)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hNorm (norm_nonneg _)))


theorem the_same_neumann_projection_and_compact_primitive_recover_every_true_smooth_gradient_and_normalized_value :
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
    ∀ (W G : Submodule ℝ H) (R : H →L[ℝ] H) (C : H →L[ℝ] Lp Y 2 μ),
      closure (W : Set H) = closure Z → G ≤ W → (G : Set H) ⊆ A →
      Set.range R = closure (G : Set H) → (∀ x, R (R x) = R x) →
      (∀ z, ⇑(C z) =ᵐ[μ] fun p => sk (z p)) →
      (∀ z ∈ closure (W : Set H), ‖z - R z‖ ^ 2 ≤ (3/4 : ℝ) * ‖C (z - R z)‖ ^ 2) →
      ∀ L : H →L[ℝ] C(↥K, ℝ),
      (∀ z ∈ G, ∀ u : E → ℝ, ContDiff ℝ 2 u → (⇑z =ᵐ[μ] jet (grad u)) →
        ∀ x : ↥K, L z x = P u x.val) →
      closure (G : Set H) = closure A ∧
      (∀ z, C (R z) = 0) ∧
      (∀ z ∈ closure (W : Set H), (C z = 0 ↔ R z = z) ∧
        (z ∈ closure (G : Set H) ↔ C z = 0)) ∧
      (∀ x ∈ closure (W : Set H), ∀ y ∈ closure (W : Set H),
        ‖(x - R x) - (y - R y)‖ ^ 2 ≤ (3/4 : ℝ) * ‖C x - C y‖ ^ 2) ∧
      ∀ u : E → ℝ, ContDiff ℝ 2 u →
        MemLp (jet (grad u)) 2 μ ∧
        ∀ z : H, (⇑z =ᵐ[μ] jet (grad u)) →
          z ∈ closure (G : Set H) ∧ R z = z ∧ (∀ x : ↥K, L z x = P u x.val) := by
  dsimp only
  intro W G R C hW hGW hGA hRange hIdem hC hEstimate L hL
  obtain ⟨hClosure, hCR, hKernel, hResidual, hSmooth⟩ :=
    KnotHolonomy.ProofExecution20261113.TheTrueSymmetricSecondDerivativeIdentifiesTheClosedGradientJetsWithExactlyTheCurlKernel.symmetric_derivatives_and_the_closed_div_curl_estimate_identify_every_curl_free_jet_as_a_fixed_gradient
      W G R C hW hGW hGA hRange hIdem hC hEstimate
  refine ⟨hClosure, hCR, hKernel, hResidual, ?_⟩
  intro u hu
  obtain ⟨hGrad, _, hFixed⟩ := hSmooth u hu
  have hMemjet := (the_actual_first_jet_in_four_slots_has_the_exact_derivative_distance_and_faithful_value
    1 (by norm_num)).1 (gradient u) hGrad
  refine ⟨hMemjet, ?_⟩
  intro z hRep
  obtain ⟨hz, hRz⟩ := hFixed z hRep
  have hRepresent (w : JetL2) (hw : w ∈ G) :
      ∃ v : Space → ℝ, ContDiff ℝ 2 v ∧ (⇑w =ᵐ[ballMeasure] firstJet (gradient v)) :=
    hGA hw
  exact ⟨hz, hRz, primitive_agrees_on_limit G L hRepresent hL hu hRep hz⟩

end KnotHolonomy.ProofExecution20261113.EverySmoothScalarHasItsTrueFixedGradientAndTheSameNormalizedPrimitiveOnTheCompletion

