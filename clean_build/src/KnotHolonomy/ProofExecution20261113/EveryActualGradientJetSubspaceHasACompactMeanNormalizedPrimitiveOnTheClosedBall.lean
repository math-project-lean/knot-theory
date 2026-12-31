import KnotHolonomy.ProofExecution20261113.TheUniformHalfHolderPrimitiveOnASubspaceGivesAnActualCompactLinearOperator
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
open KnotHolonomy.ProofExecution20261113.TheUniformHalfHolderPrimitiveOnASubspaceGivesAnActualCompactLinearOperator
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

namespace KnotHolonomy.ProofExecution20261113.EveryActualGradientJetSubspaceHasACompactMeanNormalizedPrimitiveOnTheClosedBall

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

private def normalized (f : Space → ℝ) (x : Space) : ℝ :=
  f x - (ballMeasure.real Set.univ)⁻¹ * ∫ y, f y ∂ballMeasure

private theorem gradient_linear {f g : Space → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (t : ℝ) :
    gradient (fun x => f x + t * g x) = fun x => gradient f x + t • gradient g x := by
  funext x
  apply PiLp.ext
  intro i
  have hdf := (hf.differentiable (by norm_num : (2 : ℕ∞ω) ≠ 0) x).hasFDerivAt
  have hdg := (hg.differentiable (by norm_num : (2 : ℕ∞ω) ≠ 0) x).hasFDerivAt
  change fderiv ℝ (fun p => f p + t * g p) x (axis i) =
    fderiv ℝ f x (axis i) + t * fderiv ℝ g x (axis i)
  have hfd := hdf.add (hdg.const_smul t)
  change HasFDerivAt (fun p => f p + t * g p)
    (fderiv ℝ f x + t • fderiv ℝ g x) x at hfd
  exact congrArg (fun D : Space →L[ℝ] ℝ => D (axis i)) hfd.fderiv

private theorem normalized_linear {f g : Space → ℝ}
    (hf : Continuous f) (hg : Continuous g) (t : ℝ) (x : Space) :
    normalized (fun y => f y + t * g y) x = normalized f x + t * normalized g x := by
  have hInt (a : Space → ℝ) (ha : Continuous a) : Integrable a ballMeasure :=
    (ha.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space) 1)).mono_set
      Metric.ball_subset_closedBall
  have ht : Integrable (fun y => t * g y) ballMeasure := (hInt g hg).const_mul t
  unfold normalized
  rw [integral_add (hInt f hf) ht, integral_const_mul]
  ring

private theorem zero_representative :
    ⇑(0 : ballLp) =ᵐ[ballMeasure] firstJet (gradient fun _ => 0) := by
  have hg : gradient (fun _ : Space => (0 : ℝ)) = fun _ => 0 := by
    funext x
    apply PiLp.ext
    intro i
    change fderiv ℝ (fun _ : Space => (0 : ℝ)) x (axis i) = 0
    simp
  have hj : firstJet (fun _ : Space => (0 : Space)) = fun _ => 0 := by
    funext x
    apply PiLp.ext
    intro i
    change Fin.cases (motive := fun _ : Fin 4 => Space) (0 : Space)
      (fun j => fderiv ℝ (fun _ : Space => (0 : Space)) x (axis j)) i = 0
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp
  rw [hg, hj]
  exact Lp.coeFn_zero _ _ _

private theorem represented_gradient_linear {f g : Space → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hdf : ContDiff ℝ 1 (gradient f)) (hdg : ContDiff ℝ 1 (gradient g))
    (z w : ballLp)
    (hz : ⇑z =ᵐ[ballMeasure] firstJet (gradient f))
    (hw : ⇑w =ᵐ[ballMeasure] firstJet (gradient g)) (t : ℝ) :
    ⇑(z + t • w) =ᵐ[ballMeasure] firstJet (gradient fun x => f x + t * g x) := by
  rw [gradient_linear hf hg t]
  exact ((the_actual_first_jet_in_four_slots_has_the_exact_derivative_distance_and_faithful_value
    1 zero_lt_one).2.1 (gradient f) (gradient g) hdf hdg z w hz hw).2.2 t

theorem every_actual_gradient_jet_subspace_has_its_compact_mean_normalized_primitive_on_the_closed_three_ball :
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
    ∀ W : Submodule ℝ H,
      (∀ z ∈ W, ∃ u : E → ℝ, ContDiff ℝ 2 u ∧ (⇑z =ᵐ[μ] jet (grad u))) →
      ∃ (M : ℝ) (L : H →L[ℝ] C(↥K, ℝ)), 0 < M ∧ ‖L‖ ≤ 2 * M ∧
      (∀ z ∈ W, ∀ u : E → ℝ, ContDiff ℝ 2 u → (⇑z =ᵐ[μ] jet (grad u)) →
        ∀ x : ↥K, L z x = P u x.val) ∧
      (∀ z ∈ Wᗮ, L z = 0) ∧
      (∀ z : H, ∀ x y, ‖L z x - L z y‖ ≤ M * Real.sqrt (dist x y) * ‖z‖) ∧
      IsCompact (closure (L '' Metric.closedBall (0 : H) 1)) := by
  change ∀ W : Submodule ℝ ballLp,
    (∀ z ∈ W, ∃ f : Space → ℝ, ContDiff ℝ 2 f ∧
      (⇑z =ᵐ[ballMeasure] firstJet (gradient f))) →
    ∃ (M : ℝ) (L : ballLp →L[ℝ] C(↥closedUnitBall, ℝ)), 0 < M ∧ ‖L‖ ≤ 2 * M ∧
      (∀ z ∈ W, ∀ f : Space → ℝ, ContDiff ℝ 2 f →
        (⇑z =ᵐ[ballMeasure] firstJet (gradient f)) → ∀ x : ↥closedUnitBall,
        L z x = normalized f x.val) ∧
      (∀ z ∈ Wᗮ, L z = 0) ∧
      (∀ z : ballLp, ∀ x y, ‖L z x - L z y‖ ≤ M * Real.sqrt (dist x y) * ‖z‖) ∧
      IsCompact (closure (L '' Metric.closedBall (0 : ballLp) 1))
  intro W hW
  let : CompactSpace ↥closedUnitBall :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨M, hM, hGrad, hDiff⟩ :=
    the_true_mean_zero_potentials_have_one_half_holder_and_difference_bound_in_the_gradient_jet_norm
  classical
  choose f hf hRep using fun z : W => hW z.val z.property
  let U (z : W) (x : ↥closedUnitBall) : ℝ := normalized (f z) x.val
  have hSame {a b : Space → ℝ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
      (z : ballLp)
      (hza : ⇑z =ᵐ[ballMeasure] firstJet (gradient a))
      (hzb : ⇑z =ᵐ[ballMeasure] firstJet (gradient b))
      (x : ↥closedUnitBall) : normalized a x.val = normalized b x.val := by
    have h := (hDiff a b ha hb z z hza hzb).1 x.val x.property
    rw [sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  have hLin (z w : W) (t : ℝ) (x : ↥closedUnitBall) :
      U (z + t • w) x = U z x + t * U w x := by
    let g : Space → ℝ := fun y => f z y + t * f w y
    have hg : ContDiff ℝ 2 g := (hf z).add ((hf w).const_smul t)
    have hzg : ⇑(z + t • w : W).val =ᵐ[ballMeasure] firstJet (gradient g) :=
      represented_gradient_linear (hf z) (hf w) (hGrad (f z) (hf z)).2
        (hGrad (f w) (hf w)).2 z.val w.val (hRep z) (hRep w) t
    calc
      U (z + t • w) x = normalized g x.val :=
        hSame (hf _) hg (z + t • w).val (hRep _) hzg x
      _ = U z x + t * U w x := normalized_linear (hf z).continuous (hf w).continuous t x.val
  have hZero : ContDiff ℝ 2 (fun _ : Space => (0 : ℝ)) := contDiff_const
  have hPZero (x : Space) : normalized (fun _ => 0) x = 0 := by simp [normalized]
  have hBound (z : W) (x : ↥closedUnitBall) : ‖U z x‖ ≤ 2 * M * ‖z‖ := by
    have h : ‖normalized (f z) x.val - normalized (fun _ => 0) x.val‖ ≤
        2 * M * ‖z.val - (0 : ballLp)‖ :=
      (hDiff (f z) (fun _ => 0) (hf z) hZero z.val 0 (hRep z) zero_representative).1
        x.val x.property
    rw [hPZero, sub_zero, sub_zero] at h
    exact h
  have hOsc (z : W) (x y : ↥closedUnitBall) :
      ‖U z x - U z y‖ ≤ M * Real.sqrt (dist x y) * ‖z‖ := by
    have h : ‖(normalized (f z) x.val - normalized (fun _ => 0) x.val) -
        (normalized (f z) y.val - normalized (fun _ => 0) y.val)‖ ≤
        M * Real.sqrt ‖x.val - y.val‖ * ‖z.val - (0 : ballLp)‖ :=
      (hDiff (f z) (fun _ => 0) (hf z) hZero z.val 0 (hRep z) zero_representative).2
        x.val x.property y.val y.property
    simp only [hPZero, sub_zero] at h
    change ‖U z x - U z y‖ ≤ M * Real.sqrt (dist x.val y.val) * ‖z.val‖
    rw [dist_eq_norm]
    exact h
  obtain ⟨L, hL, hRead, hOrth, hModulus, hCompact⟩ :=
    the_uniform_half_holder_reading_has_a_canonical_compact_linear_extension_with_the_same_modulus
      ballLp ↥closedUnitBall W U M hM hLin hBound hOsc
  refine ⟨M, L, hM, hL, ?_, hOrth, hModulus, hCompact⟩
  intro z hz a ha hza x
  let w : W := ⟨z, hz⟩
  exact (hRead w x).trans (hSame (hf w) ha z (hRep w) hza x)

end KnotHolonomy.ProofExecution20261113.EveryActualGradientJetSubspaceHasACompactMeanNormalizedPrimitiveOnTheClosedBall
