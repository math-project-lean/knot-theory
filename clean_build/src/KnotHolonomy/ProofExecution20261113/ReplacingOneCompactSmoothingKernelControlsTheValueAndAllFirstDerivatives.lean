import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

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

namespace KnotHolonomy.ProofExecution20261113.ReplacingOneCompactSmoothingKernelControlsTheValueAndAllFirstDerivatives

universe u


open scoped Convolution

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private abbrev average {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (q : Space → ℝ) (F : Space → V) (x : Space) : V :=
  ∫ y : Space, q y • F (x - y)

private theorem average_substitution {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (q : Space → ℝ) (F : Space → V) (x : Space) :
    average q F x = ∫ y : Space, q (x - y) • F y := by
  simpa only [average, sub_sub_cancel] using
    (integral_sub_left_eq_self (fun y : Space => q (x - y) • F y)
      (volume : Measure Space) x)

private theorem average_kernel_difference {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {F : Space → V} (hF : Continuous F) (hFc : HasCompactSupport F)
    {q k : Space → ℝ} (hq : Continuous q) (hk : Continuous k)
    {δ : ℝ} {x : Space}
    (hclose : ∀ z, F z ≠ 0 → ‖q (x - z) - k (x - z)‖ ≤ δ) :
    ‖average q F x - average k F x‖ ≤ δ * ∫ y : Space, ‖F y‖ := by
  have integrableReflected (r : Space → ℝ) (hr : Continuous r) :
      Integrable (fun y : Space => r (x - y) • F y) := by
    have htranslate : Continuous (fun y : Space => r (x - y)) :=
      hr.comp (continuous_const.sub continuous_id)
    exact (htranslate.smul hF).integrable_of_hasCompactSupport hFc.smul_left
  rw [average_substitution, average_substitution,
    ← integral_sub (integrableReflected q hq) (integrableReflected k hk)]
  have hmajor : Integrable (fun y : Space => δ * ‖F y‖) :=
    (hF.integrable_of_hasCompactSupport hFc).norm.const_mul δ
  calc
    _ ≤ ∫ y : Space, δ * ‖F y‖ := by
      apply norm_integral_le_of_norm_le hmajor
      apply Eventually.of_forall
      intro y
      by_cases hy : F y = 0
      · simp [hy]
      · rw [← sub_smul, norm_smul]
        exact mul_le_mul_of_nonneg_right (hclose y hy) (norm_nonneg _)
    _ = _ := integral_const_mul δ _

private theorem normalized_average_close {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (b : ContDiffBump (0 : Space)) {F : Space → V} (hF : Continuous F)
    {x : Space} {η : ℝ}
    (hclose : ∀ z ∈ Metric.ball x b.rOut, dist (F z) (F x) ≤ η) :
    ‖average (b.normed volume) F x - F x‖ ≤ η := by
  have h := b.dist_normed_convolution_le (μ := (volume : Measure Space))
    hF.aestronglyMeasurable hclose
  rw [dist_eq_norm] at h
  exact h

private theorem average_firstJet {f : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) {q : Space → ℝ} (hq : Continuous q) :
    ContDiff ℝ 1 (average q f) ∧
      ∀ x, fderiv ℝ (average q f) x = average q (fderiv ℝ f) x := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hqi := hq.locallyIntegrable (μ := (volume : Measure Space))
  refine ⟨hfc.contDiff_convolution_right L hqi hf, ?_⟩
  intro x
  have h := (hfc.hasFDerivAt_convolution_right L hqi hf x).fderiv
  change fderiv ℝ (average q f) x = _ at h
  refine h.trans ?_
  change (∫ y : Space, L.precompR Space (q y) (fderiv ℝ f (x - y))) =
    ∫ y : Space, q y • fderiv ℝ f (x - y)
  congr 1

private theorem translated_support_in_kernel_set {V : Type*} [Zero V]
    {F : Space → V} {S : Set Space} {x z : Space}
    (hS : tsupport F ⊆ S) (hx : x ∈ Metric.closedBall (0 : Space) 1)
    (hz : F z ≠ 0) :
    x - z ∈ (fun p : Space × Space => p.1 - p.2) ''
      (Metric.closedBall (0 : Space) 1 ×ˢ S) :=
  ⟨(x, z), ⟨hx, hS (subset_closure hz)⟩, rfl⟩

theorem one_uniform_neighborhood_of_a_smoothing_kernel_approximates_a_compact_density_and_its_true_derivative :
  let E := EuclideanSpace ℝ (Fin 3)
    ∀ f : E → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → ∀ ε : ℝ, 0 < ε →
      ∃ (K : Set E) (k : E → ℝ) (δ : ℝ), IsCompact K ∧ Continuous k ∧ 0 < δ ∧
        ∀ q : E → ℝ, Continuous q → (∀ y ∈ K, ‖q y - k y‖ < δ) →
        let g := fun x : E => ∫ y : E, q y * f (x - y)
        ContDiff ℝ 1 g ∧
    ∀ x ∈ Metric.closedBall (0 : E) 1, ‖g x - f x‖ < ε ∧
        ‖fderiv ℝ g x - fderiv ℝ f x‖ < ε := by
  dsimp only
  intro f hf hfc ε hε
  change ContDiff ℝ 1 (f : Space → ℝ) at hf
  let D : Space → Space →L[ℝ] ℝ := fderiv ℝ f
  have hD : Continuous D := hf.continuous_fderiv one_ne_zero
  have hDc : HasCompactSupport D := hfc.fderiv ℝ
  obtain ⟨rf, hrf, hmodf⟩ := Metric.uniformContinuous_iff.mp
    (hfc.uniformContinuous_of_continuous hf.continuous) (ε / 2) (half_pos hε)
  obtain ⟨rd, hrd, hmodd⟩ := Metric.uniformContinuous_iff.mp
    (hDc.uniformContinuous_of_continuous hD) (ε / 2) (half_pos hε)
  let r := min rf rd
  have hr : 0 < r := lt_min hrf hrd
  let b : ContDiffBump (0 : Space) :=
    { rIn := r / 2
      rOut := r
      rIn_pos := half_pos hr
      rIn_lt_rOut := half_lt_self hr }
  let k : Space → ℝ := b.normed volume
  have hk : Continuous k := b.continuous_normed
  have hfk (x : Space) : ‖average k f x - f x‖ ≤ ε / 2 := by
    apply normalized_average_close b hf.continuous
    intro z hz
    exact (hmodf (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left rf rd))).le
  have hdk (x : Space) : ‖average k D x - D x‖ ≤ ε / 2 := by
    apply normalized_average_close b hD
    intro z hz
    exact (hmodd (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right rf rd))).le
  -- The kernel is read only at differences between the ball and the two supports.
  let S : Set Space := tsupport f ∪ tsupport D
  let K : Set Space :=
    (fun p : Space × Space => p.1 - p.2) '' (Metric.closedBall (0 : Space) 1 ×ˢ S)
  have hS : IsCompact S := (show IsCompact (tsupport f) from hfc).union hDc
  have hK : IsCompact K :=
    ((isCompact_closedBall (0 : Space) 1).prod hS).image
      (continuous_fst.sub continuous_snd)
  let A : ℝ := ∫ y : Space, ‖f y‖
  let B : ℝ := ∫ y : Space, ‖D y‖
  have hA : 0 ≤ A := integral_nonneg (fun _ => norm_nonneg _)
  have hB : 0 ≤ B := integral_nonneg (fun _ => norm_nonneg _)
  let mass : ℝ := 1 + A + B
  have hmass : 0 < mass := by dsimp [mass]; linarith
  let δ : ℝ := (ε / 2) / mass
  have hδ : 0 < δ := div_pos (half_pos hε) hmass
  have hδmass : δ * mass = ε / 2 := div_mul_cancel₀ _ hmass.ne'
  have hδA : δ * A < ε / 2 := by
    rw [← hδmass]
    exact mul_lt_mul_of_pos_left (by dsimp [mass]; linarith) hδ
  have hδB : δ * B < ε / 2 := by
    rw [← hδmass]
    exact mul_lt_mul_of_pos_left (by dsimp [mass]; linarith) hδ
  refine ⟨K, k, δ, hK, hk, hδ, ?_⟩
  intro q hq hqk
  obtain ⟨hqSmooth, hqJet⟩ := average_firstJet hf hfc hq
  change ContDiff ℝ 1 (average q f) ∧
    ∀ x ∈ Metric.closedBall (0 : Space) 1, ‖average q f x - f x‖ < ε ∧
      ‖fderiv ℝ (average q f) x - D x‖ < ε
  refine ⟨hqSmooth, ?_⟩
  intro x hx
  have hfComparison : ‖average q f x - average k f x‖ ≤ δ * A := by
    refine average_kernel_difference hf.continuous hfc hq hk ?_
    intro z hz
    have hzK : x - z ∈ K :=
      translated_support_in_kernel_set (F := f) subset_union_left hx hz
    exact (hqk (x - z) hzK).le
  have hDComparison : ‖average q D x - average k D x‖ ≤ δ * B := by
    refine average_kernel_difference hD hDc hq hk ?_
    intro z hz
    have hzK : x - z ∈ K :=
      translated_support_in_kernel_set (F := D) subset_union_right hx hz
    exact (hqk (x - z) hzK).le
  rw [hqJet x]
  constructor
  · calc
      ‖average q f x - f x‖ ≤
          ‖average q f x - average k f x‖ + ‖average k f x - f x‖ := by
        simpa only [dist_eq_norm] using dist_triangle (average q f x) (average k f x) (f x)
      _ < ε := by linarith [hfk x]
  · calc
      ‖average q D x - D x‖ ≤
          ‖average q D x - average k D x‖ + ‖average k D x - D x‖ := by
        simpa only [dist_eq_norm] using dist_triangle (average q D x) (average k D x) (D x)
      _ < ε := by linarith [hdk x]

end KnotHolonomy.ProofExecution20261113.ReplacingOneCompactSmoothingKernelControlsTheValueAndAllFirstDerivatives
