import KnotHolonomy.ProofExecution20261113.TheActualGradientJetControlsItsUniqueMeanZeroPrimitiveOnTheClosedBall
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.TheTrueThreeDimensionalClosedBallCarriesTheHalfExponentOscillationEstimate
import KnotHolonomy.ProofExecution20261113.TheCompactReflectionAndSharpThreeDimensionalExponentControlFirstJetsWithoutBoundaryData
import KnotHolonomy.ProofExecution20261113.AFirstOrderTwoSampleReflectionProducesACompactExtensionOnTheTrueThreeBall
import KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall
import KnotHolonomy.ProofExecution20261113.TheActualReflectedCollarCarriesTheFullInteriorEnergyWithBoundedDistortion
import KnotHolonomy.ProofExecution20261113.TheReflectedExtensionBoundsItsEntireDerivativeEnergyByTheInteriorFirstJet
import KnotHolonomy.ProofExecution20261113.TheDerivedFirstJetEnergyControlsTheHalfHolderModulusIncludingBothBoundaryPoints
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
open KnotHolonomy.ProofExecution20261113.TheActualGradientJetControlsItsUniqueMeanZeroPrimitiveOnTheClosedBall
open KnotHolonomy.ProofExecution20261113.TheTrueThreeDimensionalClosedBallCarriesTheHalfExponentOscillationEstimate
open KnotHolonomy.ProofExecution20261113.TheCompactReflectionAndSharpThreeDimensionalExponentControlFirstJetsWithoutBoundaryData
open KnotHolonomy.ProofExecution20261113.AFirstOrderTwoSampleReflectionProducesACompactExtensionOnTheTrueThreeBall
open KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall
open KnotHolonomy.ProofExecution20261113.TheActualReflectedCollarCarriesTheFullInteriorEnergyWithBoundedDistortion
open KnotHolonomy.ProofExecution20261113.TheReflectedExtensionBoundsItsEntireDerivativeEnergyByTheInteriorFirstJet
open KnotHolonomy.ProofExecution20261113.TheDerivedFirstJetEnergyControlsTheHalfHolderModulusIncludingBothBoundaryPoints
open KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue

namespace KnotHolonomy.ProofExecution20261113.TheMeanZeroScalarPotentialIsUniformlyLipschitzInTheActualGradientJet

universe u


private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Slot := PiLp 2 (fun _ : Fin 4 => Space)
private abbrev unitBall := Metric.ball (0 : Space) 1
private abbrev closedUnitBall := Metric.closedBall (0 : Space) 1
private abbrev ballMeasure := (volume : Measure Space).restrict unitBall
private abbrev ballLp := Lp Slot 2 ballMeasure

private def axis (i : Fin 3) : Space := EuclideanSpace.single i (1 : ℝ)

private def gradient (f : Space → ℝ) (p : Space) : Space :=
  WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ f p (axis i))

private def firstJet (b : Space → Space) (p : Space) : Slot :=
  WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => Space)
    (b p) (fun i => fderiv ℝ b p (axis i)))

private def derivativeEnergy (f : Space → ℝ) : ℝ :=
  ∫ p in unitBall, ‖fderiv ℝ f p‖ ^ 2 + ∑ i, ‖fderiv ℝ (fderiv ℝ f) p (axis i)‖ ^ 2

private def normalized (f : Space → ℝ) (x : Space) : ℝ :=
  f x - (ballMeasure.real Set.univ)⁻¹ * ∫ y, f y ∂ballMeasure

private theorem gradient_sub {f g : Space → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    gradient (fun x => f x - g x) = fun x => gradient f x - gradient g x := by
  funext p
  apply PiLp.ext
  intro i
  have hf' := hf.differentiable (by norm_num : (2 : ℕ∞ω) ≠ 0) p
  have hg' := hg.differentiable (by norm_num : (2 : ℕ∞ω) ≠ 0) p
  change fderiv ℝ (fun x => f x - g x) p (axis i) =
    fderiv ℝ f p (axis i) - fderiv ℝ g p (axis i)
  exact congrArg (fun D : Space →L[ℝ] ℝ => D (axis i))
    (hf'.hasFDerivAt.sub hg'.hasFDerivAt).fderiv

private theorem normalized_sub {f g : Space → ℝ} (hf : Continuous f) (hg : Continuous g)
    (x : Space) : normalized (fun y => f y - g y) x = normalized f x - normalized g x := by
  have hInt (a : Space → ℝ) (ha : Continuous a) : Integrable a ballMeasure :=
    (ha.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space) 1)).mono_set
      Metric.ball_subset_closedBall
  unfold normalized
  rw [integral_sub (hInt f hf) (hInt g hg)]
  ring

private theorem represented_gradient_sub {f g : Space → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfGrad : ContDiff ℝ 1 (gradient f)) (hgGrad : ContDiff ℝ 1 (gradient g))
    (z w : ballLp)
    (hz : ⇑z =ᵐ[ballMeasure] firstJet (gradient f))
    (hw : ⇑w =ᵐ[ballMeasure] firstJet (gradient g)) :
    ⇑(z - w) =ᵐ[ballMeasure] firstJet (gradient (fun x => f x - g x)) := by
  have hJet := (the_actual_first_jet_in_four_slots_has_the_exact_derivative_distance_and_faithful_value
    1 zero_lt_one).2.1 (gradient f) (gradient g) hfGrad hgGrad z w hz hw
  rw [gradient_sub hf hg]
  have hLin : ⇑(z + (-1 : ℝ) • w) =ᵐ[ballMeasure]
      firstJet (fun x => gradient f x + (-1 : ℝ) • gradient g x) :=
    hJet.2.2 (-1)
  simpa only [neg_one_smul, sub_eq_add_neg] using hLin


theorem the_true_mean_zero_potentials_have_one_half_holder_and_difference_bound_in_the_gradient_jet_norm :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    let grad := fun (f : E → ℝ) (p : E) =>
      (WithLp.toLp 2 (fun i : Fin 3 => d i f p) : E)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let K := Metric.closedBall (0 : E) 1
    let P := fun (u : E → ℝ) (x : E) =>
      u x - (μ.real Set.univ)⁻¹ * ∫ y, u y ∂μ
    ∃ C : ℝ, 0 < C ∧
      (∀ u : E → ℝ, ContDiff ℝ 2 u → (∫ x, P u x ∂μ) = 0 ∧ ContDiff ℝ 1 (grad u)) ∧
      ∀ (u v : E → ℝ), ContDiff ℝ 2 u → ContDiff ℝ 2 v →
        ∀ z w : H, (⇑z =ᵐ[μ] jet (grad u)) → (⇑w =ᵐ[μ] jet (grad v)) →
          (∀ x ∈ K, ‖P u x - P v x‖ ≤ 2 * C * ‖z - w‖) ∧
          (∀ x ∈ K, ∀ y ∈ K,
            ‖(P u x - P v x) - (P u y - P v y)‖ ≤ C * Real.sqrt ‖x - y‖ * ‖z - w‖) := by
  change ∃ C : ℝ, 0 < C ∧
    (∀ f : Space → ℝ, ContDiff ℝ 2 f →
      (∫ x, normalized f x ∂ballMeasure) = 0 ∧ ContDiff ℝ 1 (gradient f)) ∧
    ∀ (f g : Space → ℝ), ContDiff ℝ 2 f → ContDiff ℝ 2 g →
      ∀ z w : ballLp, (⇑z =ᵐ[ballMeasure] firstJet (gradient f)) →
        (⇑w =ᵐ[ballMeasure] firstJet (gradient g)) →
        (∀ x ∈ closedUnitBall, ‖normalized f x - normalized g x‖ ≤ 2 * C * ‖z - w‖) ∧
        (∀ x ∈ closedUnitBall, ∀ y ∈ closedUnitBall,
          ‖(normalized f x - normalized g x) - (normalized f y - normalized g y)‖ ≤
            C * Real.sqrt ‖x - y‖ * ‖z - w‖)
  obtain ⟨C, hC, hMorrey⟩ :=
    the_full_first_jet_of_the_derivative_controls_the_boundary_modulus_of_every_twice_differentiable_field ℝ
  have hMain :=
    the_scalar_derivative_energy_is_the_exact_gradient_jet_energy_and_controls_the_mean_zero_primitive
      C hC hMorrey
  refine ⟨C, hC, fun f hf => ⟨(hMain f hf).2.1, (hMain f hf).1⟩, ?_⟩
  intro f g hf hg z w hz hw
  have hRep := represented_gradient_sub hf hg (hMain f hf).1 (hMain g hg).1 z w hz hw
  have hBounds := (hMain (fun x => f x - g x) (hf.sub hg)).2.2 (z - w) hRep
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · rw [← normalized_sub hf.continuous hg.continuous x]
    exact hBounds.2.1 x hx
  · rw [← normalized_sub hf.continuous hg.continuous x, ← normalized_sub hf.continuous hg.continuous y]
    exact hBounds.2.2 x hx y hy

end KnotHolonomy.ProofExecution20261113.TheMeanZeroScalarPotentialIsUniformlyLipschitzInTheActualGradientJet

