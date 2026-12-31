import KnotHolonomy.ProofExecution20261113.OriginalFilledCoulombKeepsItsActualWeakEquation
import KnotHolonomy.ProofExecution20261113.OriginalCoulombW16KeepsItsUniformStageBounds
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 5500000

namespace KnotHolonomy.ProofExecution20261113.OriginalFilledLimitHasItsActualPhysicalRegularity

open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ MetricField)
open OriginalFilledCoulombRowsShareTheirActualSubsequence (UnitL2 UnitL3)
open OriginalFilledCoulombKeepsItsActualWeakEquation
  (Field Derivatives Forcing RowTest SameWeakRows principalTest quadraticTest)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet weakJet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows physicalDelta)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace metricDelta)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow)
open OriginalGaugeCarriesItsActualSelfDualForcing (conjugateForcing)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev physicalBracket := OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear

def filledCoulombNumerator (G : MetricField) (A : Field) (D : Derivatives) (x : E4) : V :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    (fderiv ℝ (fun z => G z i j) x (S4StereographicMetric.basis i) • A j x +
      G x i j • D (i,j) x)

def filledNativeCurvature (A : Field) (D : Derivatives) (x : E4) (i j : Fin 4) : V :=
  curvatureRow (fun i => A i x) (fun i j => D (i,j) x) i j

def filledProjectedCurvature (g : MetricField) (A : Field) (D : Derivatives)
    (p : Fin 6) (x : E4) : V :=
  positiveProjectedPair (g x) (nativePairRead (filledNativeCurvature A D x)) p

def filledCoulombTest (G : MetricField) (φ : E4 → ℝ) (i : Fin 4 × Fin 4) (x : E4) : ℝ :=
  φ x * G x i.1 i.2

def filledCoulombLower (G : MetricField) (φ : E4 → ℝ)
    (L : V →L[ℝ] ℝ) (A : Field) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∫ x,
    (φ x * fderiv ℝ (fun z => G z i j) x (S4StereographicMetric.basis i)) * L (A j x) ∂μ

def filledHodgeWeight (g : MetricField) (p q : Fin 6) (x : E4) : ℝ :=
  (1 / 2 : ℝ) * ((if p = q then 1 else 0) +
    FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (g x) p q)

def filledProjectedDerivativeTest (g : MetricField) (ρ φ : E4 → ℝ)
    (p : Fin 6) (ij : Fin 4 × Fin 4) (x : E4) : ℝ :=
  φ x * ρ x * ∑ q : Fin 6, filledHodgeWeight g p q x *
    ((if ij.1 = ASDGeometry.pairFirst q ∧ ij.2 = ASDGeometry.pairSecond q then 1 else 0) -
     (if ij.1 = ASDGeometry.pairSecond q ∧ ij.2 = ASDGeometry.pairFirst q then 1 else 0))

def filledProjectedBracketTest (g : MetricField) (ρ φ : E4 → ℝ)
    (p : Fin 6) (ij : Fin 4 × Fin 4) (x : E4) : ℝ :=
  φ x * ρ x * ∑ q : Fin 6, filledHodgeWeight g p q x *
    (if ij.1 = ASDGeometry.pairFirst q ∧ ij.2 = ASDGeometry.pairSecond q then 1 else 0)

def FilledPhysicalGeometry (g G : MetricField) (ρ : E4 → ℝ)
    (n : Sphere → Fin 4 → ℝ) : Prop :=
  (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) ∧
  (∀ x ∈ ClosedBall, (g x).PosDef) ∧ physicalCoefficientRows g ρ G n

def SameOriginalFilledStages (g G : MetricField) (ρ : E4 → ℝ)
    (U : ℕ → E4 → SU2) (ξ : ℕ → E4 → PairValues)
    (a : ℕ → Field) (A : Field) (J : ℕ → Derivatives) (b e : ℕ → Forcing)
    (N M : ℝ) : Prop :=
  (∀ x ∈ Ball, ρ x ≤ 2) ∧
  (∀ k, Measurable (U k)) ∧ 0 ≤ M ∧ 0 ≤ N ∧
  Tendsto a atTop (nhds A) ∧ Tendsto e atTop (nhds 0) ∧
  (∀ k, ‖J k‖ + ‖b k‖ ≤ N) ∧ (∀ k, SameWeakRows (a k) (J k)) ∧
  (∀ k p, MemLp (fun x => ξ k x p) ⊤ (physicalVolume Ball ρ) ∧
    eLpNorm (fun x => ξ k x p) ⊤ (physicalVolume Ball ρ) ≤ ENNReal.ofReal M) ∧
  (∀ k p, (fun x => b k p x) =ᵐ[μ] fun x => conjugateForcing (U k x) (ξ k x) p) ∧
  (∀ k, filledCoulombNumerator G (a k) (J k) =ᵐ[μ] (0 : E4 → V)) ∧
  (∀ k p, filledProjectedCurvature g (a k) (J k) p =ᵐ[physicalVolume Ball ρ]
    fun x => (b k p + e k p) x)

def ExpectedActualFilledL3ValuesHaveTheirOriginalL2Read : Prop :=
  ∃ I : UnitL3 V →L[ℝ] UnitL2 V,
    ∀ a, (fun x : E4 => I a x) =ᵐ[μ] (fun x => a x)

def ExpectedActualUniformFilledL4BoundPassesToTheSameLimit : Prop :=
  ∀ (a : ℕ → Field) (A : Field) (a₄ : ℕ → Fin 4 → Lp V 4 μ) (δ : ℝ),
    0 ≤ δ → Tendsto a atTop (nhds A) → (∀ k, ‖a₄ k‖ ≤ δ) →
    (∀ k i, (fun x : E4 => a₄ k i x) =ᵐ[μ] (fun x => a k i x)) →
    ∃ A₄ : Fin 4 → Lp V 4 μ, ‖A₄‖ ≤ δ ∧
      ∀ i, (fun x : E4 => A₄ i x) =ᵐ[μ] (fun x => A i x)

def ExpectedActualScalarWeakRowsRecoverTheirBochnerJets : Prop :=
  ∀ (A : Field) (D : Derivatives), SameWeakRows A D →
    ∀ (A₂ : Fin 4 → UnitL2 V),
      (∀ i, (fun x : E4 => A₂ i x) =ᵐ[μ] (fun x => A i x)) →
      ∀ i, weakJet ((A₂ i, fun j => D (j,i)) : Jet 2)

def ExpectedActualFilledWeakJetsEnterTheSameTraceGraph : Prop :=
  ∀ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X) (A : Field) (D : Derivatives),
    actualTraceGraph X tr → SameWeakRows A D →
    ∃ a : Fin 4 → X,
      (∀ i, (fun x : E4 => (a i).val.1 x) =ᵐ[μ] (fun x => A i x)) ∧
      (∀ i j, (a i).val.2 j = D (j,i))

def ExpectedActualCompactCoulombRowsHaveTheirOriginalLinearTest : Prop :=
  ∀ (G : MetricField) (φ : E4 → ℝ) (L : V →L[ℝ] ℝ),
    (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) →
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ball →
    (∀ ij, MemLp (filledCoulombTest G φ ij) 2 μ) ∧
    ∃ T : Field →L[ℝ] ℝ, (∀ A, T A = filledCoulombLower G φ L A) ∧
      ∀ A D, principalTest (filledCoulombTest G φ) L D + T A =
        ∫ x, φ x * L (filledCoulombNumerator G A D x) ∂μ

def ExpectedActualSixProjectedRowsKeepTheOriginalHalf : Prop :=
  ∀ (g : MetricField) (A : Field) (D : Derivatives) (p : Fin 6) (x : E4),
    filledProjectedCurvature g A D p x =
      ∑ q : Fin 6, filledHodgeWeight g p q x •
        (D (ASDGeometry.pairFirst q, ASDGeometry.pairSecond q) x -
          D (ASDGeometry.pairSecond q, ASDGeometry.pairFirst q) x +
          physicalBracket (A (ASDGeometry.pairFirst q) x) (A (ASDGeometry.pairSecond q) x))

def ExpectedActualPhysicalProjectedRowsHaveTheirOriginalTwoTests : Prop :=
  ∀ (g G : MetricField) (ρ φ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ)
    (p : Fin 6) (L : V →L[ℝ] ℝ),
    FilledPhysicalGeometry g G ρ n →
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ball →
    (∀ ij, MemLp (filledProjectedDerivativeTest g ρ φ p ij) 2 μ) ∧
    (∀ ij, MemLp (filledProjectedBracketTest g ρ φ p ij) ⊤ μ) ∧
    ∀ A D,
      principalTest (filledProjectedDerivativeTest g ρ φ p) L D +
        quadraticTest physicalBracket (filledProjectedBracketTest g ρ φ p) L A =
      ∫ x, φ x * L (filledProjectedCurvature g A D p x) ∂physicalVolume Ball ρ

def ExpectedActualCompactTestsSeparateTheirSamePhysicalResidual : Prop :=
  ∀ (ν : Measure E4) [IsLocallyFiniteMeasure ν] (O : Set E4) (f : E4 → V), IsOpen O →
    LocallyIntegrableOn f O ν →
    (∀ (φ : E4 → ℝ) (L : V →L[ℝ] ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
        (∫ x, φ x * L (f x) ∂ν) = 0) →
    f =ᵐ[ν.restrict O] (0 : E4 → V)

def ExpectedActualFilledPhysicalResidualsHaveTheirRequiredIntegrability : Prop :=
  ∀ (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ)
    (A : Field) (D : Derivatives) (Z : Forcing),
    FilledPhysicalGeometry g G ρ n →
    Integrable (filledCoulombNumerator G A D) μ ∧
    ∀ p, Integrable (fun x => filledProjectedCurvature g A D p x - Z p x)
      (physicalVolume Ball ρ)

def ExpectedActualFilledPointwiseRowsUseTheirSameGraphRepresentatives : Prop :=
  ∀ (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ)
    (X : Submodule ℝ (Jet 2)) (a : Fin 4 → X) (A : Field) (D : Derivatives) (Z : Forcing),
    FilledPhysicalGeometry g G ρ n →
    (∀ i, (fun x : E4 => (a i).val.1 x) =ᵐ[μ] (fun x => A i x)) →
    (∀ i j, (a i).val.2 j = D (j,i)) →
    filledCoulombNumerator G A D =ᵐ[μ] (0 : E4 → V) →
    (∀ p, filledProjectedCurvature g A D p =ᵐ[physicalVolume Ball ρ] (fun x => Z p x)) →
    metricDelta ρ G (fun i => (a i).val) =ᵐ[μ] (0 : E4 → V) ∧
    ∀ᵐ x ∂physicalVolume Ball ρ, ∀ p,
      positiveProjectedPair (g x)
        (nativePairRead (curvatureRow (fun i => (a i).val.1 x) (fun j i => (a i).val.2 j x))) p =
        Z p x

def ExpectedActualFilledLimitsHaveTheirOriginalPointwiseRows : Prop :=
  ∀ (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ)
    (U : ℕ → E4 → SU2) (ξ : ℕ → E4 → PairValues)
    (a : ℕ → Field) (A : Field) (J : ℕ → Derivatives) (b e : ℕ → Forcing)
    (N M : ℝ) (rate : ℕ → ℕ),
    FilledPhysicalGeometry g G ρ n →
    SameOriginalFilledStages g G ρ U ξ a A J b e N M →
    ∃ (s : ℕ → ℕ) (D : Derivatives) (Z : Forcing),
      StrictMono s ∧ (∀ k, rate k ≤ s k) ∧ ‖D‖ + ‖Z‖ ≤ N ∧ SameWeakRows A D ∧
      (∀ p, MemLp (Z p) ⊤ (physicalVolume Ball ρ) ∧
        eLpNorm (Z p) ⊤ (physicalVolume Ball ρ) ≤ ENNReal.ofReal M) ∧
      filledCoulombNumerator G A D =ᵐ[μ] (0 : E4 → V) ∧
      ∀ p, filledProjectedCurvature g A D p =ᵐ[physicalVolume Ball ρ] (fun x => Z p x)

def ExpectedActualFilledLimitGivesItsSamePhysicalW16 : Prop :=
  ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V) (Dcap : ℝ), 0 ≤ Dcap →
    ∃ (η δ E Q C₃ C₆ C_sec : ℝ),
      0 < η ∧ 0 < δ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < C_sec ∧
      ∀ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
        (g G : MetricField) (ρ : E4 → ℝ) (n : Sphere → Fin 4 → ℝ)
        (U : ℕ → E4 → SU2) (ξ : ℕ → E4 → PairValues)
        (a : ℕ → Field) (A : Field) (J : ℕ → Derivatives) (b e : ℕ → Forcing)
        (a₄ : ℕ → Fin 4 → Lp V 4 μ) (N M : ℝ) (rate : ℕ → ℕ),
        actualTraceGraph X tr → FilledPhysicalGeometry g G ρ n →
        (∀ x ∈ ClosedBall, ‖g x - 1‖ < η) →
        (∀ x ∈ Ball, ∀ i j k : Fin 4,
          ‖fderiv ℝ (fun y => G y i j) x (S4StereographicMetric.basis k)‖ ≤ Dcap) →
        SameOriginalFilledStages g G ρ U ξ a A J b e N M →
        (∀ k, ‖a₄ k‖ ≤ δ) →
        (∀ k i, (fun x : E4 => a₄ k i x) =ᵐ[μ] (fun x => a k i x)) →
        ∃ (s : ℕ → ℕ) (D : Derivatives) (Z : Forcing)
          (aLimit : Fin 4 → X) (a₄Limit : Fin 4 → Lp V 4 μ),
          StrictMono s ∧ (∀ k, rate k ≤ s k) ∧ ‖D‖ + ‖Z‖ ≤ N ∧ SameWeakRows A D ∧
          (∀ p, MemLp (Z p) ⊤ (physicalVolume Ball ρ) ∧
            eLpNorm (Z p) ⊤ (physicalVolume Ball ρ) ≤ ENNReal.ofReal M) ∧
          (∀ i, (fun x : E4 => (aLimit i).val.1 x) =ᵐ[μ] (fun x => A i x)) ∧
          (∀ i j, (aLimit i).val.2 j = D (j,i)) ∧
          ‖a₄Limit‖ ≤ δ ∧ (∀ i, (fun x : E4 => a₄Limit i x) =ᵐ[μ] (fun x => A i x)) ∧
          metricDelta ρ G (fun i => (aLimit i).val) =ᵐ[μ] (0 : E4 → V) ∧
          (∀ᵐ x ∂physicalVolume Ball ρ, ∀ p,
            positiveProjectedPair (g x)
              (nativePairRead (curvatureRow (fun i => (aLimit i).val.1 x) (fun j i => (aLimit i).val.2 j x))) p =
            Z p x) ∧
          SamePhysicalLocalW16 basisColor aLimit a₄Limit ρ E (8 * Dcap) Q C₃ C₆ C_sec M


set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
open OriginalFilledCoulombKeepsItsActualWeakEquation
  (the_actual_smooth_compact_tests_have_their_original_bounded_reads
    the_same_actual_filled_physical_rows_keep_their_coulomb_limit)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalDelta)

local instance : IsFiniteMeasure μ where
  measure_univ_lt_top := by
    rw [OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact measure_ball_lt_top

private theorem ball_ae : ∀ᵐ x ∂μ, x ∈ Ball :=
  ae_restrict_mem Metric.isOpen_ball.measurableSet

private theorem physical_ac (ρ : E4 → ℝ) : physicalVolume Ball ρ ≪ μ :=
  withDensity_absolutelyContinuous _ _

private theorem eq_of_scalar_reads {u v : V} (h : ∀ L : V →L[ℝ] ℝ, L u = L v) : u = v := by
  exact SeparatingDual.eq_iff_forall_dual_eq.mpr h

private theorem scalar_read_integral {ν : Measure E4} {u : E4 → V} {t : E4 → ℝ}
    (L : V →L[ℝ] ℝ) (h : Integrable (fun x => t x • u x) ν) :
    L (∫ x, t x • u x ∂ν) = ∫ x, t x * L (u x) ∂ν := by
  rw [← L.integral_comp_comm h]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp [smul_eq_mul]

theorem the_actual_filled_l3_values_have_their_original_l2_read :
    ExpectedActualFilledL3ValuesHaveTheirOriginalL2Read := by
  obtain ⟨I, _, hI, _⟩ :=
    OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.the_actual_unit_ball_and_sphere_have_their_p3_p2_lp_reads
  exact ⟨I, hI⟩

theorem the_actual_uniform_filled_l4_bound_passes_to_the_same_limit :
    ExpectedActualUniformFilledL4BoundPassesToTheSameLimit := by
  intro a A a₄ δ hδ hLim hBound hRead
  have hEntry (i : Fin 4) : eLpNorm (A i) 4 μ ≤ ENNReal.ofReal δ := by
    have hOne : Tendsto (fun k => a k i) atTop (nhds (A i)) :=
      ((continuous_apply i).tendsto A).comp hLim
    obtain ⟨s, _, hAE⟩ := (tendstoInMeasure_of_tendsto_Lp hOne).exists_seq_tendsto_ae
    have hPoint : ∀ᵐ x ∂μ, Tendsto (fun k => a₄ (s k) i x) atTop (nhds (A i x)) := by
      filter_upwards [hAE, ae_all_iff.mpr (fun k : ℕ => hRead (s k) i)] with x hx he
      simpa only [Function.comp_apply, he] using hx
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun k => Lp.aestronglyMeasurable (a₄ (s k) i)) (A i)
      (Lp.aestronglyMeasurable (A i)) hPoint).trans ?_
    have hUpper (k : ℕ) : eLpNorm (a₄ (s k) i) 4 μ ≤ ENNReal.ofReal δ := by
      have hh := ENNReal.ofReal_le_ofReal ((norm_le_pi_norm (a₄ (s k)) i).trans (hBound (s k)))
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (a₄ (s k) i))] at hh
      exact hh
    calc
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal δ) atTop :=
        Filter.liminf_le_liminf (Eventually.of_forall hUpper)
      _ = _ := liminf_const _
  have hm (i : Fin 4) : MemLp (A i) 4 μ :=
    (hEntry i).trans_lt ENNReal.ofReal_lt_top
  let A₄ (i : Fin 4) : Lp V 4 μ := (hm i).toLp (A i)
  refine ⟨A₄, (pi_norm_le_iff_of_nonempty A₄).2 ?_, fun i => (hm i).coeFn_toLp⟩
  intro i
  rw [Lp.norm_toLp, ← ENNReal.toReal_ofReal hδ]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hEntry i)

theorem the_actual_scalar_weak_rows_recover_their_bochner_jets :
    ExpectedActualScalarWeakRowsRecoverTheirBochnerJets := by
  intro A D hRows A₂ hA₂ i ψ hψ hcs hs j
  obtain ⟨hDψ, hψTop, _⟩ :=
    the_actual_smooth_compact_tests_have_their_original_bounded_reads ψ hψ hcs
  have hLeft : Integrable (fun x => ψ x • D (j,i) x) μ :=
    (hψTop.smul (Lp.memLp (D (j,i)))).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hRight :
      Integrable (fun x => fderiv ℝ ψ x (S4StereographicMetric.basis j) • A₂ i x) μ :=
    ((hDψ j).smul (Lp.memLp (A₂ i))).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  apply eq_of_scalar_reads
  intro L
  change L (∫ x, ψ x • D (j,i) x ∂μ) =
    L (-(∫ x, fderiv ℝ ψ x (S4StereographicMetric.basis j) • A₂ i x ∂μ))
  rw [map_neg, scalar_read_integral L hLeft, scalar_read_integral L hRight]
  rw [hRows i j ψ L hψ hcs hs]
  congr 1
  apply integral_congr_ae
  filter_upwards [hA₂ i] with x hx
  simp only [hx]

theorem the_actual_filled_weak_jets_enter_the_same_trace_graph :
    ExpectedActualFilledWeakJetsEnterTheSameTraceGraph := by
  intro X tr A D hGraph hRows
  obtain ⟨I, hI⟩ := the_actual_filled_l3_values_have_their_original_l2_read
  let A₂ : Fin 4 → UnitL2 V := fun i => I (A i)
  have hA₂ : ∀ i, (fun x : E4 => A₂ i x) =ᵐ[μ] (fun x => A i x) := fun i => hI (A i)
  have hJet := the_actual_scalar_weak_rows_recover_their_bochner_jets A D hRows A₂ hA₂
  let a (i : Fin 4) : X := ⟨(A₂ i, fun j => D (j,i)), by
    change ((A₂ i, fun j => D (j,i)) : Jet 2) ∈ (X : Set (Jet 2))
    rw [hGraph.1]
    exact hJet i⟩
  exact ⟨a, hA₂, fun _ _ => rfl⟩

theorem the_actual_six_projected_rows_keep_the_original_half :
    ExpectedActualSixProjectedRowsKeepTheOriginalHalf := by
  classical
  intro g A D p x
  let w := nativePairRead (filledNativeCurvature A D x)
  change (1 / 2 : ℝ) •
      (w p + ∑ q : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
        (g x) p q • w q) = ∑ q : Fin 6, filledHodgeWeight g p q x • w q
  simp only [filledHodgeWeight, mul_smul, add_smul, ← Finset.smul_sum, Finset.sum_add_distrib,
    ite_smul, one_smul, zero_smul]; simp



private theorem ball_coeff_memLp {t : E4 → ℝ} (ht : ContinuousOn t ClosedBall)
    (p : ℝ≥0∞) : MemLp t p μ := by
  have hBall := ht.mono (Metric.ball_subset_closedBall : Ball ⊆ ClosedBall)
  have hMeas : AEStronglyMeasurable t μ :=
    hBall.aestronglyMeasurable Metric.isOpen_ball.measurableSet
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E4) 1).bddAbove_image ht.norm
  apply MemLp.of_bound hMeas C
  filter_upwards [ball_ae] with x hx
  exact hC ⟨x, Metric.ball_subset_closedBall hx, rfl⟩

private theorem weighted_integrable {ν : Measure E4} {t : E4 → ℝ} {u : E4 → V}
    (ht : MemLp t ⊤ ν) (hu : Integrable u ν) :
    Integrable (fun x => t x • u x) ν :=
  memLp_one_iff_integrable.mp (ht.smul (memLp_one_iff_integrable.mpr hu))

private theorem weighted_scalar_integrable {ν : Measure E4} {t : E4 → ℝ} {u : E4 → V}
    (L : V →L[ℝ] ℝ) (ht : MemLp t ⊤ ν) (hu : Integrable u ν) :
    Integrable (fun x => t x * L (u x)) ν := by
  simpa only [Function.comp_def, map_smul, smul_eq_mul] using
    L.integrable_comp (weighted_integrable ht hu)

private theorem row_integral {f : Fin 4 × Fin 4 → E4 → ℝ}
    (hf : ∀ ij, Integrable (f ij) μ) :
    (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, f (i,j) x ∂μ) =
      ∫ x, ∑ i : Fin 4, ∑ j : Fin 4, f (i,j) x ∂μ := by
  have hi (i : Fin 4) : Integrable (fun x => ∑ j : Fin 4, f (i,j) x) μ :=
    integrable_finsetSum _ (fun j _ => hf (i,j))
  rw [integral_finsetSum Finset.univ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ =>
    (integral_finsetSum Finset.univ (fun j _ => hf (i,j))).symm

private theorem row_sum_integrable {W : Type*} [NormedAddCommGroup W]
    {f : Fin 4 × Fin 4 → E4 → W} (hf : ∀ ij, Integrable (f ij) μ) :
    Integrable (fun x => ∑ i : Fin 4, ∑ j : Fin 4, f (i,j) x) μ := by
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hf (i,j)))

private def coulombLowerWeight (G : MetricField) (φ : E4 → ℝ)
    (ij : Fin 4 × Fin 4) (x : E4) : ℝ :=
  φ x * fderiv ℝ (fun z => G z ij.1 ij.2) x (S4StereographicMetric.basis ij.1)

private theorem coulombPrincipal_continuous (G : MetricField) (φ : E4 → ℝ)
    (hG : ∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) (hφ : Continuous φ)
    (ij : Fin 4 × Fin 4) : Continuous (filledCoulombTest G φ ij) :=
  hφ.mul (hG ij.1 ij.2).continuous

private theorem coulombLower_continuous (G : MetricField) (φ : E4 → ℝ)
    (hG : ∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) (hφ : Continuous φ)
    (ij : Fin 4 × Fin 4) : Continuous (coulombLowerWeight G φ ij) :=
  hφ.mul (((hG ij.1 ij.2).continuous_fderiv (by simp)).clm_apply continuous_const)

private theorem l3_weighted_row_clm (t : E4 → ℝ) (L : V →L[ℝ] ℝ) (ht : MemLp t ⊤ μ) :
    ∃ T : UnitL3 V →L[ℝ] ℝ, ∀ a, T a = ∫ x, t x * L (a x) ∂μ := by
  let C := (eLpNormEssSup t μ).toReal
  have hTop : eLpNormEssSup t μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top ht.aestronglyMeasurable]
    exact ht.eLpNorm_lt_top.ne
  have hBound : ∀ᵐ x ∂μ, |t x| ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (f := t) (μ := μ)] with x hx
    simpa only [toReal_enorm, Real.norm_eq_abs] using ENNReal.toReal_mono hTop hx
  obtain ⟨_, _, hOp⟩ :=
    OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry.the_same_bounded_weak_test_is_an_actual_continuous_linear_map ℝ
  obtain ⟨T, hT, _⟩ := hOp t C ht.aestronglyMeasurable ENNReal.toReal_nonneg hBound
  let ν := OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry.μ
  let Φ : UnitL3 V →L[ℝ] ℝ := T.comp (L.compLpL 3 ν)
  refine ⟨Φ, fun a => ?_⟩
  change T (L.compLpL 3 ν a) = ∫ x, t x * L (a x) ∂ν
  rw [hT]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLpL (p := 3) (μ := ν) a] with x hx
  rw [smul_eq_mul, hx]

theorem the_actual_compact_coulomb_rows_have_their_original_linear_test :
    ExpectedActualCompactCoulombRowsHaveTheirOriginalLinearTest := by
  intro G φ L hG hφ _hcs _hs
  have hP := coulombPrincipal_continuous G φ hG hφ.continuous
  have hLower := coulombLower_continuous G φ hG hφ.continuous
  have hBound (ij : Fin 4 × Fin 4) : MemLp (coulombLowerWeight G φ ij) ⊤ μ :=
    ball_coeff_memLp (hLower ij).continuousOn _
  choose T hT using fun ij => l3_weighted_row_clm (coulombLowerWeight G φ ij) L (hBound ij)
  let R : Field →L[ℝ] ℝ :=
    ∑ i : Fin 4, ∑ j : Fin 4, (T (i,j)).comp (ContinuousLinearMap.proj j)
  have hR (A : Field) : R A = filledCoulombLower G φ L A := by
    simp only [R, _root_.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, hT, coulombLowerWeight, filledCoulombLower]
  refine ⟨fun ij => ball_coeff_memLp (hP ij).continuousOn _, R, hR, ?_⟩
  intro A D
  rw [hR]
  let f (ij : Fin 4 × Fin 4) (x : E4) := filledCoulombTest G φ ij x * L (D ij x)
  let k (ij : Fin 4 × Fin 4) (x : E4) := coulombLowerWeight G φ ij x * L (A ij.2 x)
  have hf (ij : Fin 4 × Fin 4) : Integrable (f ij) μ :=
    weighted_scalar_integrable L (ball_coeff_memLp (hP ij).continuousOn _)
      ((Lp.memLp (D ij)).integrable (by norm_num))
  have hk (ij : Fin 4 × Fin 4) : Integrable (k ij) μ :=
    weighted_scalar_integrable L (hBound ij) ((Lp.memLp (A ij.2)).integrable (by norm_num))
  change (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, f (i,j) x ∂μ) +
    (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, k (i,j) x ∂μ) = _
  rw [row_integral hf, row_integral hk,
    ← integral_add (row_sum_integrable hf) (row_sum_integrable hk)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [filledCoulombNumerator, map_sum, map_add, map_smul, smul_eq_mul,
    Finset.mul_sum, mul_add, f, k, filledCoulombTest, coulombLowerWeight]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring



private theorem hodge_weight_continuousOn (g : MetricField)
    (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (hPos : ∀ x ∈ ClosedBall, (g x).PosDef) (p q : Fin 6) :
    ContinuousOn (filledHodgeWeight g p q) ClosedBall := by
  have hG : Continuous g :=
    continuous_pi fun i => continuous_pi fun j => (hg i j).continuous
  have hInv : ContinuousOn (fun x => (g x)⁻¹) ClosedBall := by
    intro x hx
    have hReal : ContinuousAt (Ring.inverse : ℝ → ℝ) (g x).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hPos x hx).det_pos.ne'
    exact (continuousAt_matrix_inv (g x) hReal).comp_continuousWithinAt
      hG.continuousAt.continuousWithinAt
  have hEntry (i j : Fin 4) : ContinuousOn (fun x => (g x)⁻¹ i j) ClosedBall :=
    (continuous_id.matrix_elem i j).comp_continuousOn' hInv
  unfold filledHodgeWeight
  apply continuousOn_const.mul
  apply continuousOn_const.add
  simp_rw [FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.1]
  apply (Real.continuous_sqrt.comp hG.matrix_det).continuousOn.mul
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro j _
  exact ((hEntry _ _).mul (hEntry _ _)).mul continuousOn_const

private theorem projected_test_continuousOn (g G : MetricField) (ρ φ : E4 → ℝ)
    (n : Sphere → Fin 4 → ℝ) (hGeom : FilledPhysicalGeometry g G ρ n)
    (hφ : Continuous φ) (p : Fin 6) (ij : Fin 4 × Fin 4) :
    ContinuousOn (filledProjectedDerivativeTest g ρ φ p ij) ClosedBall ∧
      ContinuousOn (filledProjectedBracketTest g ρ φ p ij) ClosedBall := by
  have hφρ := (hφ.mul hGeom.2.2.1.continuous).continuousOn (s := ClosedBall)
  have hHodge := hodge_weight_continuousOn g hGeom.1 hGeom.2.1 p
  exact ⟨hφρ.mul (continuousOn_finsetSum _ fun q _ => (hHodge q).mul continuousOn_const),
    hφρ.mul (continuousOn_finsetSum _ fun q _ => (hHodge q).mul continuousOn_const)⟩

private theorem bracket_row_integrable (A : Field) (i j : Fin 4) :
    Integrable (fun x => physicalBracket (A i x) (A j x)) μ := by
  have h₂ (k : Fin 4) : MemLp (A k) 2 μ :=
    (Lp.memLp (A k)).mono_exponent (by norm_num)
  exact (physicalBracket.memLp_of_bilin 1 (h₂ i) (h₂ j)).integrable le_rfl

private theorem physical_scalar_integral (g G : MetricField) (ρ : E4 → ℝ)
    (n : Sphere → Fin 4 → ℝ) (hGeom : FilledPhysicalGeometry g G ρ n) (f : E4 → ℝ) :
    (∫ x, f x ∂physicalVolume Ball ρ) = ∫ x, ρ x * f x ∂μ := by
  change (∫ x, f x ∂μ.withDensity (fun x => ENNReal.ofReal (ρ x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀
    hGeom.2.2.1.continuous.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ball_ae] with x hx
  rw [ENNReal.toReal_ofReal ((hGeom.2.2.2.2.1 x (Metric.ball_subset_closedBall hx)).1.le),
    smul_eq_mul]

private theorem sum_select_pairs (c : Fin 6 → ℝ) (u v : Fin 6 → Fin 4)
    (F : Fin 4 → Fin 4 → ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, (∑ q : Fin 6,
      c q * (if i = u q ∧ j = v q then 1 else 0)) * F i j) =
      ∑ q : Fin 6, c q * F (u q) (v q) := by
  calc
    _ = ∑ ij : Fin 4 × Fin 4, ∑ q : Fin 6, c q *
          ((if ij.1 = u q ∧ ij.2 = v q then 1 else 0) * F ij.1 ij.2) := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_mul, mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      simp [ite_and, ite_mul]

private theorem projected_scalar_rows_pointwise (g : MetricField) (ρ φ : E4 → ℝ)
    (p : Fin 6) (L : V →L[ℝ] ℝ) (A : Field) (D : Derivatives) (x : E4) :
    (∑ i : Fin 4, ∑ j : Fin 4, filledProjectedDerivativeTest g ρ φ p (i,j) x *
      L (D (i,j) x)) +
    (∑ i : Fin 4, ∑ j : Fin 4, filledProjectedBracketTest g ρ φ p (i,j) x *
      L (physicalBracket (A i x) (A j x))) =
    ρ x * (φ x * L (filledProjectedCurvature g A D p x)) := by
  let w : Fin 6 → ℝ := fun q => filledHodgeWeight g p q x
  let d : Fin 4 → Fin 4 → ℝ := fun i j => L (D (i,j) x)
  let b : Fin 4 → Fin 4 → ℝ := fun i j => L (physicalBracket (A i x) (A j x))
  let u := ASDGeometry.pairFirst
  let v := ASDGeometry.pairSecond
  have hD :
      (∑ i : Fin 4, ∑ j : Fin 4, filledProjectedDerivativeTest g ρ φ p (i,j) x * d i j) =
        (φ x * ρ x) * ((∑ q : Fin 6, w q * d (u q) (v q)) -
          ∑ q : Fin 6, w q * d (v q) (u q)) := by
    rw [← sum_select_pairs w u v d, ← sum_select_pairs w v u d]
    simp only [filledProjectedDerivativeTest, w, u, v, mul_sub, sub_mul,
      Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hB :
      (∑ i : Fin 4, ∑ j : Fin 4, filledProjectedBracketTest g ρ φ p (i,j) x * b i j) =
        (φ x * ρ x) * ∑ q : Fin 6, w q * b (u q) (v q) := by
    rw [← sum_select_pairs w u v b]
    simp only [filledProjectedBracketTest, w, u, v, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  change (∑ i : Fin 4, ∑ j : Fin 4, filledProjectedDerivativeTest g ρ φ p (i,j) x * d i j) +
    (∑ i : Fin 4, ∑ j : Fin 4, filledProjectedBracketTest g ρ φ p (i,j) x * b i j) = _
  rw [hD, hB, the_actual_six_projected_rows_keep_the_original_half g A D p x]
  simp only [map_sum, map_smul, map_add, map_sub, smul_eq_mul]
  change _ = ρ x * (φ x * ∑ q : Fin 6, w q * (d (u q) (v q) - d (v q) (u q) + b (u q) (v q)))
  simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

theorem the_actual_physical_projected_rows_have_their_original_two_tests :
    ExpectedActualPhysicalProjectedRowsHaveTheirOriginalTwoTests := by
  intro g G ρ φ n p L hGeom hφ _hcs _hs
  have hTest := projected_test_continuousOn g G ρ φ n hGeom hφ.continuous p
  refine ⟨fun ij => ball_coeff_memLp (hTest ij).1 _, fun ij => ball_coeff_memLp (hTest ij).2 _, ?_⟩
  intro A D
  let f (ij : Fin 4 × Fin 4) (x : E4) :=
    filledProjectedDerivativeTest g ρ φ p ij x * L (D ij x)
  let k (ij : Fin 4 × Fin 4) (x : E4) :=
    filledProjectedBracketTest g ρ φ p ij x * L (physicalBracket (A ij.1 x) (A ij.2 x))
  have hf (ij : Fin 4 × Fin 4) : Integrable (f ij) μ :=
    weighted_scalar_integrable L (ball_coeff_memLp (hTest ij).1 _)
      ((Lp.memLp (D ij)).integrable (by norm_num))
  have hk (ij : Fin 4 × Fin 4) : Integrable (k ij) μ :=
    weighted_scalar_integrable L (ball_coeff_memLp (hTest ij).2 _)
      (bracket_row_integrable A ij.1 ij.2)
  change (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, f (i,j) x ∂μ) +
    (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, k (i,j) x ∂μ) = _
  rw [row_integral hf, row_integral hk, ← integral_add (row_sum_integrable hf) (row_sum_integrable hk),
    physical_scalar_integral g G ρ n hGeom]
  exact integral_congr_ae (Eventually.of_forall (projected_scalar_rows_pointwise g ρ φ p L A D))



private theorem physical_measure_bound (ρ : E4 → ℝ) (hρ : Continuous ρ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ physicalVolume Ball ρ ≤ C • μ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E4) 1).bddAbove_image hρ.continuousOn.norm
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, ?_⟩
  change μ.withDensity (fun x => ENNReal.ofReal (ρ x)) ≤ ENNReal.ofReal C • μ
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [ball_ae] with x hx
  apply ENNReal.ofReal_le_ofReal
  exact (le_abs_self (ρ x)).trans (by
    simpa only [Real.norm_eq_abs] using hC ⟨x, Metric.ball_subset_closedBall hx, rfl⟩)

private theorem physical_integrable (ρ : E4 → ℝ) (hρ : Continuous ρ)
    {f : E4 → V} (hf : Integrable f μ) : Integrable f (physicalVolume Ball ρ) := by
  obtain ⟨C, hC, hLe⟩ := physical_measure_bound ρ hρ
  exact (hf.smul_measure hC).mono_measure hLe

private theorem projected_integrable (g : MetricField) (A : Field) (D : Derivatives)
    (p : Fin 6) (hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j))
    (hPos : ∀ x ∈ ClosedBall, (g x).PosDef) :
    Integrable (filledProjectedCurvature g A D p) μ := by
  have hEq := the_actual_six_projected_rows_keep_the_original_half g A D p
  refine (integrable_finsetSum Finset.univ ?_).congr (Eventually.of_forall fun x => (hEq x).symm)
  intro q _
  let i := ASDGeometry.pairFirst q
  let j := ASDGeometry.pairSecond q
  have hi : Integrable (fun x => D (i,j) x) μ :=
    (Lp.memLp (D (i,j))).integrable (by norm_num)
  have hj : Integrable (fun x => D (j,i) x) μ :=
    (Lp.memLp (D (j,i))).integrable (by norm_num)
  exact weighted_integrable (ball_coeff_memLp (hodge_weight_continuousOn g hg hPos p q) _)
    ((hi.sub hj).add (bracket_row_integrable A i j))

theorem the_actual_filled_physical_residuals_have_their_required_integrability :
    ExpectedActualFilledPhysicalResidualsHaveTheirRequiredIntegrability := by
  intro g G ρ n A D Z hGeom
  have hρ := hGeom.2.2.1.continuous
  constructor
  · unfold filledCoulombNumerator
    refine row_sum_integrable (f := fun ij x =>
      fderiv ℝ (fun z => G z ij.1 ij.2) x (S4StereographicMetric.basis ij.1) • A ij.2 x +
        G x ij.1 ij.2 • D ij x) ?_
    rintro ⟨i,j⟩
    have hG := hGeom.2.2.2.1
    have hDG : Continuous (fun x => fderiv ℝ (fun z => G z i j) x
        (S4StereographicMetric.basis i)) :=
      ((hG i j).continuous_fderiv (by simp)).clm_apply continuous_const
    exact (weighted_integrable (ball_coeff_memLp hDG.continuousOn _)
      ((Lp.memLp (A j)).integrable (by norm_num))).add
        (weighted_integrable (ball_coeff_memLp (hG i j).continuous.continuousOn _)
          ((Lp.memLp (D (i,j))).integrable (by norm_num)))
  · intro p
    have hP := projected_integrable g A D p hGeom.1 hGeom.2.1
    have hZ : Integrable (fun x => Z p x) μ := (Lp.memLp (Z p)).integrable (by norm_num)
    exact physical_integrable ρ hρ (hP.sub hZ)

theorem the_actual_compact_tests_separate_their_same_physical_residual :
    ExpectedActualCompactTestsSeparateTheirSamePhysicalResidual := by
  intro ν _ O f hO hf hTest
  apply (ae_restrict_iff' hO.measurableSet).2
  apply hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf
  intro φ hφ hcs hs
  have hInt : Integrable (fun x => φ x • f x) ν := by
    have hInd : (tsupport φ).indicator (fun x => φ x • f x) = (fun x => φ x • f x) := by
      funext x
      by_cases hx : x ∈ tsupport φ
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, zero_smul]
    rw [← hInd, indicator_smul]
    have hFI : Integrable ((tsupport φ).indicator f) ν :=
      (integrable_indicator_iff hcs.measurableSet).mpr (hf.integrableOn_compact_subset hs hcs)
    exact weighted_integrable (hφ.continuous.memLp_top_of_hasCompactSupport hcs ν) hFI
  apply eq_of_scalar_reads
  intro L
  rw [scalar_read_integral L hInt, map_zero]
  exact hTest φ L hφ hcs hs

theorem the_actual_filled_pointwise_rows_use_their_same_graph_representatives :
    ExpectedActualFilledPointwiseRowsUseTheirSameGraphRepresentatives := by
  intro g G ρ n X a A D Z _ hA hD hC hP
  have hValues := ae_all_iff.mpr hA
  have hCurv : ∀ᵐ x ∂μ, ∀ i j,
      curvatureRow (fun i => (a i).val.1 x) (fun j i => (a i).val.2 j x) i j =
        filledNativeCurvature A D x i j := by
    filter_upwards [hValues] with x h i j
    simp only [curvatureRow, filledNativeCurvature, hD, h]
    rfl
  constructor
  · filter_upwards [hValues, hC] with x h hc
    change physicalDelta ρ G (fun j x => (a j).val.1 x)
      (fun i j x => (a j).val.2 i x) x = 0
    have hEq : physicalDelta ρ G (fun j x => (a j).val.1 x)
        (fun i j x => (a j).val.2 i x) x =
        -(ρ x)⁻¹ • filledCoulombNumerator G A D x := by
      simp only [physicalDelta, filledCoulombNumerator, hD, h]
      rfl
    rw [hEq]
    change filledCoulombNumerator G A D x = 0 at hc
    rw [hc, smul_zero]
  · have hCurvPhys := (physical_ac ρ).ae_le hCurv
    filter_upwards [hCurvPhys, ae_all_iff.mpr hP] with x hc hp p
    have hPair : nativePairRead (curvatureRow (fun i => (a i).val.1 x)
        (fun j i => (a i).val.2 j x)) = nativePairRead (filledNativeCurvature A D x) :=
      funext fun q => hc _ _
    rw [hPair]
    exact hp p



theorem the_actual_filled_limits_have_their_original_pointwise_rows :
    ExpectedActualFilledLimitsHaveTheirOriginalPointwiseRows := by
  intro g G ρ n U ξ a A J b e N M rate hGeom hStages
  obtain ⟨hρHi, hU, hM, hN, hA, hE, hBound, hRows, hΞ, hConj, hCstage, hPstage⟩ := hStages
  have hCoeff := hGeom.2.2
  have hρPos (x : E4) (hx : x ∈ Ball) : 0 < ρ x :=
    (hCoeff.2.2.1 x (Metric.ball_subset_closedBall hx)).1
  obtain ⟨s, D, Z, hs, hRate, hNorm, hWeak, hForcing, hCTest, hPTest⟩ :=
    the_same_actual_filled_physical_rows_keep_their_coulomb_limit
      ρ U ξ a A J b e N M rate physicalBracket hCoeff.1.continuous.measurable
      hρPos hρHi hU hM hN hA hE hBound hRows hΞ hConj
  obtain ⟨hIntC, hIntP⟩ :=
    the_actual_filled_physical_residuals_have_their_required_integrability g G ρ n A D Z hGeom
  have hDi : μ.restrict Ball = μ := Measure.restrict_eq_self_of_ae_mem ball_ae
  have hC : filledCoulombNumerator G A D =ᵐ[μ] (0 : E4 → V) := by
    rw [← hDi]
    apply the_actual_compact_tests_separate_their_same_physical_residual μ Ball _ Metric.isOpen_ball
      hIntC.integrableOn.locallyIntegrableOn
    intro φ L hφ hcs hSupp
    obtain ⟨hP, T, _, hEq⟩ :=
      the_actual_compact_coulomb_rows_have_their_original_linear_test G φ L
        hCoeff.2.1 hφ hcs hSupp
    rw [← hEq]
    apply hCTest _ _ _ hP
    intro k
    rw [hEq]
    have ht : (fun x => φ x * L (filledCoulombNumerator G (a k) (J k) x)) =ᵐ[μ] 0 := by
      filter_upwards [hCstage k] with x hx
      change filledCoulombNumerator G (a k) (J k) x = 0 at hx
      simp [hx]
    rw [integral_congr_ae ht]
    simp only [Pi.zero_apply, integral_zero]
  have hP (p : Fin 6) :
      filledProjectedCurvature g A D p =ᵐ[physicalVolume Ball ρ] (fun x => Z p x) := by
    let ν := physicalVolume Ball ρ
    obtain ⟨C, hCtop, hMeasure⟩ := physical_measure_bound ρ hCoeff.1.continuous
    let _ : IsFiniteMeasure ν := ⟨by
      refine (hMeasure univ).trans_lt ?_
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hCtop) (measure_lt_top μ univ)⟩
    have hRestrict : ν.restrict Ball = ν :=
      Measure.restrict_eq_self_of_ae_mem ((physical_ac ρ).ae_le ball_ae)
    have hz : (fun x => filledProjectedCurvature g A D p x - Z p x) =ᵐ[ν] (0 : E4 → V) := by
      rw [← hRestrict]
      apply the_actual_compact_tests_separate_their_same_physical_residual ν Ball _ Metric.isOpen_ball
        (hIntP p).integrableOn.locallyIntegrableOn
      intro φ L hφ hcs hSupp
      obtain ⟨hP, hQ, hEq⟩ := the_actual_physical_projected_rows_have_their_original_two_tests
        g G ρ φ n p L hGeom hφ hcs hSupp
      have hTests := hPTest p φ _ _ L hφ.continuous hcs hP hQ (fun k => by
        rw [hEq]
        apply integral_congr_ae
        filter_upwards [hPstage k p] with x hx
        rw [hx])
      rw [hEq] at hTests
      have hCint : Integrable (filledProjectedCurvature g A D p) ν :=
        physical_integrable ρ hCoeff.1.continuous
          (projected_integrable g A D p hGeom.1 hGeom.2.1)
      have hZint : Integrable (fun x => Z p x) ν :=
        physical_integrable ρ hCoeff.1.continuous ((Lp.memLp (Z p)).integrable (by norm_num))
      have hφν := hφ.continuous.memLp_top_of_hasCompactSupport hcs ν
      simp only [map_sub, mul_sub]
      rw [integral_sub (weighted_scalar_integrable L hφν hCint)
        (weighted_scalar_integrable L hφν hZint), hTests, sub_self]
    filter_upwards [hz] with x h
    exact sub_eq_zero.mp h
  exact ⟨s, D, Z, hs, hRate, hNorm, hWeak, hForcing, hC, hP⟩

private theorem actualAd_at_one (v : V) : actualAd (1 : SU2) v = v := by
  obtain ⟨hInjective, _, _, _, hAd⟩ :=
    OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.the_original_adjoint_rows_read_the_same_unitary_matrix
  apply hInjective
  rw [hAd]
  change (1 : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) *
    OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead v *
      star (1 : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) = _
  simp

theorem the_same_actual_filled_limit_gives_its_physical_w16 :
    ExpectedActualFilledLimitGivesItsSamePhysicalW16 := by
  intro m basisColor Dcap hDcap
  obtain ⟨η, δ, E, Q, C₃, C₆, C_sec, hη, hδ, hE, hQ, hC₃, hC₆, hCsec, hStageW16⟩ :=
    OriginalCoulombW16KeepsItsUniformStageBounds.the_same_actual_coulomb_w16_has_its_uniform_physical_stage_constants
      m basisColor Dcap hDcap
  refine ⟨η, δ, E, Q, C₃, C₆, C_sec, hη, hδ, hE, hQ, hC₃, hC₆, hCsec, ?_⟩
  intro X tr g G ρ n U ξ a A J b e a₄ N M rate hTrace hGeom hClose hDG hStages hBounds hRead
  obtain ⟨s, D, Z, hs, hRate, hNorm, hWeak, hZ, hC, hP⟩ :=
    the_actual_filled_limits_have_their_original_pointwise_rows g G ρ n U ξ a A J b e N M rate
      hGeom hStages
  obtain ⟨aLimit, hA, hJ⟩ :=
    the_actual_filled_weak_jets_enter_the_same_trace_graph X tr A D hTrace hWeak
  obtain ⟨a₄Limit, hL4, hA₄⟩ :=
    the_actual_uniform_filled_l4_bound_passes_to_the_same_limit a A a₄ δ hδ.le hStages.2.2.2.2.1
      hBounds hRead
  obtain ⟨hDelta, hProjected⟩ :=
    the_actual_filled_pointwise_rows_use_their_same_graph_representatives
      g G ρ n X aLimit A D Z hGeom hA hJ hC hP
  let F (i j : Fin 4) (x : E4) : V :=
    curvatureRow (fun i => (aLimit i).val.1 x) (fun j i => (aLimit i).val.2 j x) i j
  have hAd : ∀ᵐ x ∂μ, ∀ i j, F i j x = actualAd (1 : SU2) (F i j x) :=
    Eventually.of_forall (fun x i j => (actualAd_at_one (F i j x)).symm)
  have hL4Read (i : Fin 4) :
      (fun x : E4 => a₄Limit i x) =ᵐ[μ] fun x => (aLimit i).val.1 x :=
    (hA₄ i).trans (hA i).symm
  have hReg := hStageW16 X tr g G ρ n hTrace hGeom.1 hGeom.2.1 hGeom.2.2 hClose hDG
    aLimit a₄Limit F (fun _ => (1 : SU2)) (fun x p => Z p x) M
    measurable_const hStages.2.2.1 hL4 hL4Read hDelta hZ hProjected hAd
  exact ⟨s, D, Z, aLimit, a₄Limit, hs, hRate, hNorm, hWeak, hZ,
    hA, hJ, hL4, hA₄, hDelta, hProjected, hReg⟩


end KnotHolonomy.ProofExecution20261113.OriginalFilledLimitHasItsActualPhysicalRegularity
