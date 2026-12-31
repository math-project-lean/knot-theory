import KnotHolonomy.ProofExecution20261113.TheInteriorAverageOnTheThreeBallHasItsTrueFirstDerivativeTranslationError
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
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
open KnotHolonomy.ProofExecution20261113.TheInteriorAverageOnTheThreeBallHasItsTrueFirstDerivativeTranslationError
open KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue

namespace KnotHolonomy.ProofExecution20261113.BoundedFirstJetsHaveOneUniformInteriorApproximationInTheActualOneNorm

universe u

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Slots := PiLp 2 (fun _ : Fin 4 => Space)
private abbrev axis (i : Fin 3) := EuclideanSpace.single i (1 : ℝ)
private abbrev unitBall := Metric.ball (0 : Space) 1
private abbrev μ : Measure Space := volume.restrict unitBall
private abbrev Jets := Lp Slots 2 μ

private abbrev firstJet (f : Space → Space) (x : Space) : Slots :=
  WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => Space)
    (f x) (fun i => fderiv ℝ f x (axis i)))

private def jetDensity (f : Space → Space) (x : Space) : ℝ :=
  ‖f x‖ ^ 2 + ∑ i : Fin 3, ‖fderiv ℝ f x (axis i)‖ ^ 2

private def uniformBound : ℝ := 3 * μ.real univ + 1

private lemma uniformBound_pos : 0 < uniformBound := by
  have hμ : 0 ≤ μ.real univ := measureReal_nonneg
  unfold uniformBound
  linarith

private lemma continuous_integrable {g : Space → ℝ} (hg : Continuous g) : Integrable g μ :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space) 1)).mono_set
    Metric.ball_subset_closedBall

private lemma derivative_norm_le (D : Space →L[ℝ] Space) :
    ‖D‖ ≤ ∑ i : Fin 3, ‖D (axis i)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound D (Finset.sum_nonneg fun i _ => norm_nonneg (D (axis i)))
  intro x
  have hx : x = ∑ i : Fin 3, x i • axis i := by
    symm
    simpa only [axis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  conv_lhs => rw [hx]
  rw [map_sum]
  calc
    _ ≤ ∑ i : Fin 3, ‖D (x i • axis i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin 3, ‖x i‖ * ‖D (axis i)‖ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, norm_smul]
    _ ≤ ∑ i : Fin 3, ‖x‖ * ‖D (axis i)‖ :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x i) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_comm]

private lemma unit_jet_bounds {f : Space → Space} (hf : ContDiff ℝ 1 f)
    (z : Jets) (hz : ‖z‖ ≤ 1) (hfz : ⇑z =ᵐ[μ] firstJet f) :
    (∫ x, ‖f x‖ ∂μ) ≤ uniformBound ∧ (∫ x, ‖fderiv ℝ f x‖ ∂μ) ≤ uniformBound := by
  have hzero : ⇑(0 : Jets) =ᵐ[μ] firstJet (fun _ => 0) := by
    filter_upwards [Lp.coeFn_zero Slots 2 μ] with x hx
    rw [hx]
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change (0 : Space) = fderiv ℝ (fun _ : Space => (0 : Space)) x (axis j)
      simp
  have hjet := the_actual_first_jet_in_four_slots_has_the_exact_derivative_distance_and_faithful_value
    (1 : ℝ) zero_lt_one
  have hdist := (hjet.2.1 f (fun _ : Space => (0 : Space)) hf contDiff_const z 0 hfz hzero).1
  have henergy : (∫ x, jetDensity f x ∂μ) ≤ 1 := by
    have heq : ‖z‖ ^ 2 = ∫ x, jetDensity f x ∂μ := by
      simpa only [sub_zero, jetDensity, axis] using hdist
    rw [← heq]
    simpa using pow_le_pow_left₀ (norm_nonneg z) hz 2
  have hD : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hK : Continuous (jetDensity f) := by
    unfold jetDensity
    apply (hf.continuous.norm.pow 2).add
    exact continuous_finsetSum _ fun i _ => (hD.clm_apply continuous_const).norm.pow 2
  have hInt : (∫ x, (3 + jetDensity f x) ∂μ) ≤ uniformBound := by
    rw [integral_add (continuous_integrable continuous_const) (continuous_integrable hK),
      integral_const, smul_eq_mul, mul_comm (μ.real univ), uniformBound]
    exact add_le_add (le_refl _) henergy
  constructor
  · refine (integral_mono (continuous_integrable hf.continuous.norm)
      (continuous_integrable (continuous_const.add hK)) (fun x => ?_)).trans hInt
    change ‖f x‖ ≤ 3 + jetDensity f x
    unfold jetDensity
    have hsum := Finset.sum_nonneg (s := Finset.univ)
      (fun i _ => sq_nonneg ‖fderiv ℝ f x (axis i)‖)
    nlinarith [sq_nonneg (‖f x‖ - 1 / 2)]
  · refine (integral_mono (continuous_integrable hD.norm)
      (continuous_integrable (continuous_const.add hK)) (fun x => ?_)).trans hInt
    calc
      ‖fderiv ℝ f x‖ ≤ ∑ i : Fin 3, ‖fderiv ℝ f x (axis i)‖ := derivative_norm_le _
      _ ≤ ∑ i : Fin 3, (1 + ‖fderiv ℝ f x (axis i)‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        nlinarith [sq_nonneg (‖fderiv ℝ f x (axis i)‖ - 1 / 2)]
      _ ≤ 3 + jetDensity f x := by
        have hthree : (∑ _ : Fin 3, (1 : ℝ)) = 3 := by
          norm_num [Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_add_distrib, hthree, jetDensity]
        linarith [sq_nonneg ‖f x‖]

theorem the_same_scaled_averages_approximate_every_smooth_representative_uniformly_in_the_first_jet_unit_ball :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let bump := fun (ε : ℝ) (hε : 0 < ε) =>
      (⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ : ContDiffBump (0 : E))
    let avg := fun (ε : ℝ) (hε : 0 < ε) (r : ℝ) (f : E → E) (x : E) =>
      ∫ y : E, (bump ε hε).normed volume y • f (r • (x - y))
    let S := {f : E → E | ContDiff ℝ 1 f ∧ ∃ z : H, ‖z‖ ≤ 1 ∧ (⇑z =ᵐ[μ] jet f)}
    ∀ δ : ℝ, 0 < δ → ∃ (ε r M : ℝ) (hε : 0 < ε), 3 / 4 ≤ r ∧ r < 1 ∧ r * (1 + ε) < 1 ∧
      ∀ f ∈ S, (∫ x, ‖f x‖ ∂μ) ≤ M ∧ Continuous (avg ε hε r f) ∧
        (∫ x, ‖avg ε hε r f x - f x‖ ∂μ) < δ := by
  dsimp only
  intro δ hδ
  let ε := min (1 / 8 : ℝ) (δ / (16 * uniformBound))
  have hC := uniformBound_pos
  have hden : 0 < 16 * uniformBound := by positivity
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hδ hden)
  have hsmall : ε ≤ 1 / 8 := min_le_left _ _
  have hscale : ε * (16 * uniformBound) ≤ δ :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  let r := 1 - ε
  have hr : 3 / 4 ≤ r := by dsimp [r]; linarith
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have hfit : r * (1 + ε) < 1 := by
    dsimp [r]
    nlinarith [sq_pos_of_pos hε]
  refine ⟨ε, r, uniformBound, hε, hr, hr₁, hfit, ?_⟩
  intro f hf
  obtain ⟨hf, z, hz, hrep⟩ := hf
  obtain ⟨hval, hderiv⟩ := unit_jet_bounds hf z hz hrep
  obtain ⟨havg, herror⟩ :=
    on_the_original_three_ball_the_inward_scaled_smooth_average_has_its_true_translation_error
      ε r hε hr hr₁ hfit f hf
  refine ⟨hval, havg, herror.trans_lt ?_⟩
  have hcoef : 0 ≤ 4 * (1 - r + ε) := by dsimp [r]; linarith
  refine (mul_le_mul_of_nonneg_left hderiv hcoef).trans_lt ?_
  dsimp [r]
  nlinarith

end KnotHolonomy.ProofExecution20261113.BoundedFirstJetsHaveOneUniformInteriorApproximationInTheActualOneNorm
