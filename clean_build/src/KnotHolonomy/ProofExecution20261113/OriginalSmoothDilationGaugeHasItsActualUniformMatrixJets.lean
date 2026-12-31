import KnotHolonomy.ProofExecution20261113.OriginalUnitBallWeakGaugeSuppliesItsActualMatrixRows
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets

open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 μ Jet weakJet)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead actualGaugeRows)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy (dilatedConnection)
open OriginalUnitBallWeakGaugeSuppliesItsActualMatrixRows (FirstJet)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (ClosedBall)
open OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative (Closed readClosed)

abbrev V := ASDAdjoint.AdjointModel

def direction {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : E4 → W) (k : Fin 4) (x : E4) : W :=
  fderiv ℝ f x (S4StereographicMetric.basis k)

def ReverseGaugeRows (U : SU2) (A : Fin 4 → V) (J : Fin 4 → Fin 4 → V)
    (P : Fin 4 → Matrix2) (K : Fin 4 → Fin 4 → Matrix2)
    (a : Fin 4 → V) (j : Fin 4 → Fin 4 → V) : Prop :=
  (∀ i, P i = (U : Matrix2) * matrixRead (A i) - matrixRead (a i) * (U : Matrix2)) ∧
  ∀ k i, K k i = P k * matrixRead (A i) + (U : Matrix2) * matrixRead (J k i) -
    matrixRead (j k i) * (U : Matrix2) - matrixRead (a i) * P k

def ExpectedActualSpecialUnitaryChartMatrixBound : Prop :=
  (∀ U : SU2, ‖(U : Matrix2)‖ ≤ 1 ∧ ‖(((U⁻¹ : SU2) : Matrix2))‖ ≤ 1) ∧
  ∃ C : ℝ, 0 < C ∧ (∀ v : V, ‖matrixRead v‖ ≤ C * ‖v‖) ∧
    ∀ X Y : Matrix2, ‖X * Y‖ ≤ C * ‖X‖ * ‖Y‖

def ExpectedActualReverseGaugeDerivativeRows : Prop :=
  ∀ (U : SU2) (A : Fin 4 → V) (J : Fin 4 → Fin 4 → V)
    (P : Fin 4 → Matrix2) (K : Fin 4 → Fin 4 → Matrix2)
    (a : Fin 4 → V) (j : Fin 4 → Fin 4 → V),
    actualGaugeRows U A J P K a j → ReverseGaugeRows U A J P K a j

def ExpectedActualSmoothConnectionHasCommonDilationCoefficientBounds : Prop :=
  ∀ A : Fin 4 → E4 → V, (∀ i, ContDiff ℝ ∞ (A i)) →
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
        (∀ i, ContDiff ℝ ∞ (dilatedConnection r A i)) ∧
        (∀ x ∈ ClosedBall, ∀ i, ‖dilatedConnection r A i x‖ ≤ M) ∧
        ∀ x ∈ ClosedBall, ∀ k i, ‖direction (dilatedConnection r A i) k x‖ ≤ M

def ExpectedActualGaugeWeakMatrixJetBound : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∃ C : ℝ, 0 < C ∧
  ∀ (G : Jet Matrix2) (U : E4 → SU2) (A : Fin 4 → E4 → V)
    (a : Fin 4 → FirstJet) (a₄ : Fin 4 → Lp V 4 μ) (a₁₂ : Fin 4 → Lp V 12 μ) (M : ℝ),
    0 ≤ M → (∀ i, ContDiff ℝ ∞ (A i)) →
    (∀ᵐ x ∂μ, (∀ i, ‖A i x‖ ≤ M) ∧ ∀ k i, ‖direction (A i) k x‖ ≤ M) →
    ((fun x : E4 => G.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) →
    (∀ i, (fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (a i).1 x) →
    (∀ i, (fun x : E4 => a₁₂ i x) =ᵐ[μ] fun x => (a i).1 x) →
    (∀ᵐ x ∂μ, actualGaugeRows (U x) (fun i => A i x) (fun k i => direction (A i) k x)
      (fun i => G.2.1 i x) (fun k i => G.2.2 i k x) (fun i => (a i).1 x) (fun k i => (a i).2 k x)) →
    ∃ P : Fin 4 → Lp Matrix2 12 μ,
      (∀ i, (fun x : E4 => P i x) =ᵐ[μ] fun x => G.2.1 i x) ∧
      ‖P‖ ≤ C * (M + ‖a₁₂‖) ∧
      ‖G‖ ≤ C * (1 + (M + ‖a₁₂‖) * (1 + M + ‖a₄‖) + ‖a‖)

def ExpectedActualSmoothDilationGaugesHaveUniformSecondJets : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ A : Fin 4 → E4 → V, (∀ i, ContDiff ℝ ∞ (A i)) →
    ∃ C M : ℝ, 0 < C ∧ 0 ≤ M ∧
    ∀ (t : ℕ → Icc (0 : ℝ) 1) (G : ℕ → Jet Matrix2) (U : ℕ → E4 → SU2)
      (a : ℕ → Fin 4 → FirstJet) (a₄ : ℕ → Fin 4 → Lp V 4 μ)
      (a₁₂ : ℕ → Fin 4 → Lp V 12 μ) (N : ℝ),
      0 ≤ N → (∀ n, ‖a n‖ ≤ N ∧ ‖a₄ n‖ ≤ N ∧ ‖a₁₂ n‖ ≤ N) →
      (∀ n, (fun x : E4 => (G n).1 x) =ᵐ[μ] fun x => (U n x : Matrix2)) →
      (∀ n i, (fun x : E4 => a₄ n i x) =ᵐ[μ] fun x => (a n i).1 x) →
      (∀ n i, (fun x : E4 => a₁₂ n i x) =ᵐ[μ] fun x => (a n i).1 x) →
      (∀ n, ∀ᵐ x ∂μ, actualGaugeRows (U n x)
        (fun i => dilatedConnection (t n) A i x)
        (fun k i => direction (dilatedConnection (t n) A i) k x)
        (fun i => (G n).2.1 i x) (fun k i => (G n).2.2 i k x)
        (fun i => (a n i).1 x) (fun k i => (a n i).2 k x)) →
      ∃ P : ℕ → Fin 4 → Lp Matrix2 12 μ,
        (∀ n i, (fun x : E4 => P n i x) =ᵐ[μ] fun x => (G n).2.1 i x) ∧
        ∀ n, ‖P n‖ ≤ C * (M + N) ∧ ‖G n‖ ≤ C * (1 + (M + N) * (1 + M + N) + N)

def ExpectedActualUniformContinuousGaugeRepresentatives : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : CompactSpace Closed := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)
  ∀ (G : ℕ → Jet Matrix2) (U : ℕ → E4 → SU2) (M : ℝ),
    0 ≤ M → (∀ n, weakJet (G n) ∧ ‖G n‖ ≤ M) →
    (∀ n, (fun x : E4 => (G n).1 x) =ᵐ[μ] fun x => (U n x : Matrix2)) →
    ∃ (f : ℕ → C(Closed, Matrix2)) (C : ℝ), 0 < C ∧
      (∀ n, (readClosed (f n)) =ᵐ[μ] fun x => (G n).1 x) ∧
      (∀ n x, f n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      (∀ n, ∀ x : Closed, ‖f n x‖ ≤ C * M) ∧
      ∀ n, ∀ x y : Closed, ‖f n x - f n y‖ ≤ C * M * ‖(x : E4) - (y : E4)‖ ^ (2 / 3 : ℝ)


open scoped NNReal
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (Ball L3)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (transformedValue transformedDerivative)
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
  (the_actual_su2_matrix_algebra_has_its_real_continuous_maps
    the_actual_adjoint_matrix_read_has_its_skew_trace_projection)
open OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative
  (the_same_continuous_closed_representative_is_unique
    the_same_second_weak_jet_has_its_actual_continuous_representative)

open private matrix_inverse_left from
  KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
open private derivative_of_dilated_connection from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩

private instance : IsFiniteMeasure μ := by
  constructor
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact measure_ball_lt_top

private lemma unitary_matrix_bound (U : SU2) : ‖(U : Matrix2)‖ ≤ 1 := by
  refine (Matrix.norm_le_iff (by norm_num : (0 : ℝ) ≤ 1)).2 fun i j => ?_
  have hR := congrArg (fun M : Matrix2 => (M i i).re)
    (Unitary.mul_star_self_of_mem U.property.1)
  have hS : ‖(U : Matrix2) i 0‖ ^ 2 + ‖(U : Matrix2) i 1‖ ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.mul_conj', ← Complex.ofReal_pow] using hR
  fin_cases j
  · change ‖(U : Matrix2) i 0‖ ≤ 1
    nlinarith [sq_nonneg (‖(U : Matrix2) i 0‖ - 1), sq_nonneg ‖(U : Matrix2) i 1‖]
  · change ‖(U : Matrix2) i 1‖ ≤ 1
    nlinarith [sq_nonneg (‖(U : Matrix2) i 1‖ - 1), sq_nonneg ‖(U : Matrix2) i 0‖]

theorem the_actual_special_unitary_chart_matrices_have_their_uniform_bounds :
    ExpectedActualSpecialUnitaryChartMatrixBound := by
  obtain ⟨m, _, _, hm, _, _, _⟩ := the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  obtain ⟨read, _, hr, _, _, _⟩ := the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  let C : ℝ := 1 + ‖read‖ + ‖m‖
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨fun U => ⟨unitary_matrix_bound U, unitary_matrix_bound U⁻¹⟩, C, hC, ?_, ?_⟩
  · intro v
    have hh : ‖read v‖ ≤ ‖read‖ * ‖v‖ := read.le_opNorm v
    rw [hr] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [norm_nonneg m]) (norm_nonneg _))
  · intro X Y
    have hh : ‖m X Y‖ ≤ ‖m‖ * ‖X‖ * ‖Y‖ := m.le_opNorm₂ X Y
    rw [hm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [norm_nonneg read]) (norm_nonneg _))
      (norm_nonneg _))

theorem the_same_gauge_rows_recover_their_actual_derivatives :
    ExpectedActualReverseGaugeDerivativeRows := by
  intro U A J P K a j h
  let G := (U : Matrix2)
  let Q := ((U⁻¹ : SU2) : Matrix2)
  have hQU : Q * G = 1 := matrix_inverse_left U
  have hA (i : Fin 4) : matrixRead (a i) = (G * matrixRead (A i) - P i) * Q := by
    rw [h.2.1 i, transformedValue]
    change G * matrixRead (A i) * Q - P i * Q = _
    rw [sub_mul]
  have hFirst (i : Fin 4) : P i = G * matrixRead (A i) - matrixRead (a i) * G := by
    have ha : matrixRead (a i) * G = G * matrixRead (A i) - P i := by
      rw [hA i, mul_assoc, hQU, mul_one]
    rw [ha]
    abel
  refine ⟨hFirst, fun k i => ?_⟩
  have hDiff : matrixRead (j k i) =
      (P k * matrixRead (A i) + G * matrixRead (J k i) - K k i -
        matrixRead (a i) * P k) * Q := by
    rw [h.2.2 k i, transformedDerivative, hA i]
    change ((P k * matrixRead (A i) + G * matrixRead (J k i)) * Q +
      (G * matrixRead (A i)) * (-(Q * P k * Q)) -
        (K k i * Q + P i * (-(Q * P k * Q)))) = _
    noncomm_ring
  have hJ : matrixRead (j k i) * G =
      P k * matrixRead (A i) + G * matrixRead (J k i) - K k i - matrixRead (a i) * P k := by
    rw [hDiff, mul_assoc, hQU, mul_one]
  change K k i = P k * matrixRead (A i) + G * matrixRead (J k i) -
    matrixRead (j k i) * G - matrixRead (a i) * P k
  rw [hJ]
  abel

private lemma direction_continuous {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : E4 → W} (hf : ContDiff ℝ ∞ f) (i : Fin 4) : Continuous (direction f i) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

theorem the_same_smooth_connection_has_its_uniform_dilation_coefficients :
    ExpectedActualSmoothConnectionHasCommonDilationCoefficientBounds := by
  intro A hA
  let f : E4 → (Fin 4 → V) × (Fin 4 → Fin 4 → V) :=
    fun x => (fun i => A i x, fun k i => direction (A i) k x)
  have hf : Continuous f := (continuous_pi fun i => (hA i).continuous).prodMk
    (continuous_pi fun k => continuous_pi fun i => direction_continuous (hA i) k)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E4) 1).exists_bound_of_continuousOn hf.continuousOn
  let L := max 0 M
  have hL : 0 ≤ L := le_max_left _ _
  have hL₁ (x : E4) (hx : x ∈ ClosedBall) (i : Fin 4) : ‖A i x‖ ≤ L :=
    (norm_le_pi_norm (f x).1 i).trans ((norm_fst_le (f x)).trans ((hM x hx).trans (le_max_right _ _)))
  have hL₂ (x : E4) (hx : x ∈ ClosedBall) (k i : Fin 4) : ‖direction (A i) k x‖ ≤ L :=
    (norm_le_pi_norm ((f x).2 k) i).trans ((norm_le_pi_norm (f x).2 k).trans
      ((norm_snd_le (f x)).trans ((hM x hx).trans (le_max_right _ _))))
  refine ⟨L, hL, fun r hr => ?_⟩
  have hCircle (x : E4) (hx : x ∈ ClosedBall) : r • x ∈ ClosedBall := by
    change r • x ∈ Metric.closedBall (0 : E4) 1
    change x ∈ Metric.closedBall (0 : E4) 1 at hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans hx
  refine ⟨fun i => ((hA i).comp (contDiff_id.const_smul r)).const_smul r, ?_, ?_⟩
  · intro x hx i
    rw [dilatedConnection, norm_smul, Real.norm_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans (hL₁ _ (hCircle x hx) i)
  · intro x hx k i
    rw [direction, derivative_of_dilated_connection isOpen_univ
      (fun i => (hA i).contDiffOn) r x (mem_univ _) i, norm_smul,
      Real.norm_of_nonneg (sq_nonneg r)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.1 hr.2)).trans
      (hL₂ _ (hCircle x hx) k i)




local instance : ENNReal.HolderTriple (12 : ℝ≥0∞) 4 3 where
  inv_add_inv_eq_inv := by
    change (((12 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((3 : ℝ≥0) : ℝ≥0∞)⁻¹)
    rw [← ENNReal.coe_inv (by norm_num : (12 : ℝ≥0) ≠ 0),
      ← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ← ENNReal.coe_inv (by norm_num : (3 : ℝ≥0) ≠ 0)]
    norm_cast
    norm_num

private abbrev volumeFactor (p : ℝ≥0∞) : ℝ := (μ univ ^ (p.toReal⁻¹ : ℝ)).toReal
private abbrev volumeCompare : ℝ := (μ univ ^ (1 / 4 : ℝ)).toReal

private lemma constantLp_bound {W : Type*} [NormedAddCommGroup W]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp W p μ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) : ‖f‖ ≤ volumeFactor p * M := by
  have hVol : μ univ ^ (p.toReal⁻¹ : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (measure_ne_top μ univ)
  have q := ENNReal.toReal_mono (ENNReal.mul_ne_top hVol ENNReal.ofReal_ne_top)
    (eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable f) h)
  simpa only [Lp.norm_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] using q

private lemma boundedLp {W : Type*} [NormedAddCommGroup W] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : E4 → W} (hMeas : AEStronglyMeasurable f μ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) :
    ∃ a : Lp W p μ, (fun x : E4 => a x) =ᵐ[μ] f ∧ ‖a‖ ≤ volumeFactor p * M := by
  have hf : MemLp f p μ := (memLp_top_of_bound hMeas M h).mono_exponent le_top
  exact ⟨hf.toLp f, hf.coeFn_toLp, constantLp_bound _ hM
    ((hf.coeFn_toLp.and h).mono fun _ ⟨he, hb⟩ => by simpa [he] using hb)⟩

private lemma norm_three_from_twelve (p : Lp Matrix2 12 μ) (q : Lp Matrix2 3 μ)
    (h : (fun x : E4 => p x) =ᵐ[μ] fun x => q x) : ‖q‖ ≤ ‖p‖ * volumeCompare := by
  have hVol : μ univ ^ (1 / 4 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ)
  have hExp : 1 / (3 : ℝ≥0∞).toReal - 1 / (12 : ℝ≥0∞).toReal = (1 / 4 : ℝ) := by norm_num
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (3 : ℝ≥0∞) ≤ 12)
    (Lp.aestronglyMeasurable p)
  rw [hExp, eLpNorm_congr_ae h] at hh
  simpa only [Lp.norm_def, ENNReal.toReal_mul] using
    (ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top p) hVol) hh)

private lemma readLp_norm (read : V →L[ℝ] Matrix2) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp V p μ) {B M : ℝ} (hB : ‖read‖ ≤ B) (hM : ‖f‖ ≤ M) :
    ‖read.compLpL p μ f‖ ≤ B * M :=
  ((read.compLpL p μ).le_opNorm f).trans
    (mul_le_mul ((read.norm_compLpL_le).trans hB) hM (norm_nonneg f) ((norm_nonneg read).trans hB))

private lemma productLp_norm (m : Matrix2 →L[ℝ] Matrix2 →L[ℝ] Matrix2)
    {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r] [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (f : Lp Matrix2 p μ) (g : Lp Matrix2 q μ) {B F G : ℝ}
    (hB : ‖m‖ ≤ B) (hF : ‖f‖ ≤ F) (hG : ‖g‖ ≤ G) :
    ‖m.holder r f g‖ ≤ B * F * G :=
  (m.norm_holder_apply_apply_le (r := r) f g).trans
    (mul_le_mul (mul_le_mul hB hF (norm_nonneg f) ((norm_nonneg m).trans hB)) hG
      (norm_nonneg g)
      (mul_nonneg ((norm_nonneg m).trans hB) ((norm_nonneg f).trans hF)))

private lemma productLp_read (m : Matrix2 →L[ℝ] Matrix2 →L[ℝ] Matrix2)
    (hm : ∀ a b, m a b = a * b) {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    {f : Lp Matrix2 p μ} {g : Lp Matrix2 q μ} {F G : E4 → Matrix2}
    (hf : (fun x : E4 => f x) =ᵐ[μ] F) (hg : (fun x : E4 => g x) =ᵐ[μ] G) :
    (fun x : E4 => m.holder r f g x) =ᵐ[μ] fun x => F x * G x :=
  (m.coeFn_holder (r := r) f g).trans
    ((hf.and hg).mono fun _ ⟨hfx, hgx⟩ => (hm _ _).trans (congrArg₂ (· * ·) hfx hgx))

private lemma add_read {p : ℝ≥0∞} {f g : Lp Matrix2 p μ} {F G : E4 → Matrix2}
    (hf : (fun x : E4 => f x) =ᵐ[μ] F) (hg : (fun x : E4 => g x) =ᵐ[μ] G) :
    (fun x : E4 => (f + g) x) =ᵐ[μ] fun x => F x + G x := by
  filter_upwards [Lp.coeFn_add f g, hf, hg] with x hx hfx hgx
  exact hx.trans (congrArg₂ (· + ·) hfx hgx)

private lemma sub_read {p : ℝ≥0∞} {f g : Lp Matrix2 p μ} {F G : E4 → Matrix2}
    (hf : (fun x : E4 => f x) =ᵐ[μ] F) (hg : (fun x : E4 => g x) =ᵐ[μ] G) :
    (fun x : E4 => (f - g) x) =ᵐ[μ] fun x => F x - G x := by
  filter_upwards [Lp.coeFn_sub f g, hf, hg] with x hx hfx hgx
  exact hx.trans (congrArg₂ (· - ·) hfx hgx)

private lemma norm_add_sub_sub_le {W : Type*} [NormedAddCommGroup W] (a b c d : W) :
    ‖a + b - c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  (norm_sub_le (a + b - c) d).trans (add_le_add
    ((norm_sub_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)) le_rfl)

private lemma power_factor_le {B x y : ℝ} (hB : 1 ≤ B) {k n : ℕ} (hkn : k ≤ n)
    (hx : 0 ≤ x) (hxy : x ≤ y) : B ^ k * x ≤ B ^ n * y :=
  mul_le_mul (pow_le_pow_right₀ hB hkn) hxy hx (pow_nonneg (le_trans zero_le_one hB) _)

private lemma power_products (B x y : ℝ) (p q : ℕ) :
    B * (B ^ p * x) * (B ^ q * y) = B ^ (p + q + 1) * (x * y) := by
  rw [pow_succ, pow_add]
  ring

private lemma unit_left_products (B x : ℝ) : B * B * (B ^ 2 * x) = B ^ 4 * x := by
  ring

private lemma unit_right_products (B x : ℝ) : B * (B * x) * B = B ^ 3 * x := by
  ring

theorem the_same_actual_gauge_has_its_matrix_jet_bound :
    ExpectedActualGaugeWeakMatrixJetBound := by
  obtain ⟨m, _, _, hm, _, _, _⟩ := the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  obtain ⟨read, _, hr, _, _, _⟩ := the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  obtain ⟨B, hB, hBm, hBr, hBTop, hB₃, hB₄, hB₁₂, hBC⟩ :
      ∃ B : ℝ, 1 ≤ B ∧ ‖m‖ ≤ B ∧ ‖read‖ ≤ B ∧ volumeFactor ⊤ ≤ B ∧
        volumeFactor 3 ≤ B ∧ volumeFactor 4 ≤ B ∧ volumeFactor 12 ≤ B ∧ volumeCompare ≤ B := by
    have hv (p : ℝ≥0∞) : 0 ≤ volumeFactor p := ENNReal.toReal_nonneg
    have hvc : 0 ≤ volumeCompare := ENNReal.toReal_nonneg
    have hm₀ : 0 ≤ ‖m‖ := norm_nonneg m
    have hr₀ : 0 ≤ ‖read‖ := norm_nonneg read
    refine ⟨1 + ‖m‖ + ‖read‖ + volumeFactor ⊤ + volumeFactor 3 + volumeFactor 4 +
      volumeFactor 12 + volumeCompare, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [hv ⊤, hv 3, hv 4, hv 12]
  have hBp : 0 < B := zero_lt_one.trans_le hB
  let C := 4 * B ^ 7
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro G U A a a₄ a₁₂ M hM hA hBound hG ha₄ ha₁₂ hRows
  let D := M + ‖a₁₂‖
  let T := 1 + D * (1 + M + ‖a₄‖) + ‖a‖
  have hD : 0 ≤ D := add_nonneg hM (norm_nonneg _)
  have hDM : M ≤ D := le_add_of_nonneg_right (norm_nonneg _)
  have hDT : D ≤ T := by
    have h := mul_le_mul_of_nonneg_left
      (show (1 : ℝ) ≤ 1 + M + ‖a₄‖ by linarith [norm_nonneg a₄]) hD
    dsimp [T]
    linarith [norm_nonneg a]
  have hTProd : 0 ≤ D * (1 + M + ‖a₄‖) := mul_nonneg hD (by positivity)
  have hT₁ : 1 ≤ T := by dsimp only [T]; linarith [norm_nonneg a]
  have hTa : ‖a‖ ≤ T := by dsimp only [T]; linarith
  have hTDM : D * M ≤ T := by
    have h := mul_le_mul_of_nonneg_left
      (show M ≤ 1 + M + ‖a₄‖ by linarith [norm_nonneg a₄]) hD
    dsimp [T]
    linarith [norm_nonneg a]
  have hTD₄ : D * ‖a₄‖ ≤ T := by
    have h := mul_le_mul_of_nonneg_left (show ‖a₄‖ ≤ 1 + M + ‖a₄‖ by linarith) hD
    dsimp [T]
    linarith [norm_nonneg a]
  have hCN : B ^ 7 ≤ C := by
    change B ^ 7 ≤ 4 * B ^ 7
    exact le_mul_of_one_le_left (pow_nonneg hBp.le _) (by norm_num)
  have hAEntry (i : Fin 4) : ∀ᵐ x ∂μ, ‖matrixRead (A i x)‖ ≤ B * M := by
    filter_upwards [hBound] with x hx
    rw [← hr]
    exact (read.le_opNorm _).trans (mul_le_mul hBr (hx.1 i) (norm_nonneg _) hBp.le)
  have hJEntry (k i : Fin 4) : ∀ᵐ x ∂μ, ‖matrixRead (direction (A i) k x)‖ ≤ B * M := by
    filter_upwards [hBound] with x hx
    rw [← hr]
    exact (read.le_opNorm _).trans (mul_le_mul hBr (hx.2 k i) (norm_nonneg _) hBp.le)
  have hACont (i : Fin 4) : Continuous (fun x => matrixRead (A i x)) :=
    (read.continuous.comp (hA i).continuous).congr (fun x => hr _)
  have hJCont (k i : Fin 4) : Continuous (fun x => matrixRead (direction (A i) k x)) :=
    (read.continuous.comp (direction_continuous (hA i) k)).congr (fun x => hr _)
  have hUM : AEStronglyMeasurable (fun x : E4 => (U x : Matrix2)) μ :=
    (Lp.aestronglyMeasurable G.1).congr hG
  obtain ⟨gTop, hgTop, hgTopNorm⟩ := boundedLp (p := ⊤) hUM zero_le_one
    (.of_forall fun x => unitary_matrix_bound (U x))
  have hgBound : ‖gTop‖ ≤ B := hgTopNorm.trans (by simpa using hBTop)
  have hM' : 0 ≤ B * M := mul_nonneg hBp.le hM
  choose A₁₂ hA₁₂ hnA₁₂ using fun i =>
    boundedLp (p := 12) (hACont i).aestronglyMeasurable hM' (hAEntry i)
  choose A₄ hA₄ hnA₄ using fun i =>
    boundedLp (p := 4) (hACont i).aestronglyMeasurable hM' (hAEntry i)
  choose J₃ hJ₃ hnJ₃ using fun k i =>
    boundedLp (p := 3) (hJCont k i).aestronglyMeasurable hM' (hJEntry k i)
  have hScale {p : ℝ≥0∞} (h : volumeFactor p ≤ B) :
      volumeFactor p * (B * M) ≤ B ^ 2 * M :=
    (mul_le_mul_of_nonneg_right h hM').trans_eq (by rw [pow_two, mul_assoc])
  let b₁₂ (i : Fin 4) := read.compLpL 12 μ (a₁₂ i)
  let b₄ (i : Fin 4) := read.compLpL 4 μ (a₄ i)
  let bj (k i : Fin 4) := read.compLpL 3 μ ((a i).2 k)
  have hb₁₂ (i : Fin 4) : (fun x : E4 => b₁₂ i x) =ᵐ[μ] fun x => matrixRead ((a i).1 x) :=
    (read.coeFn_compLpL (a₁₂ i)).trans ((ha₁₂ i).mono fun _ hx =>
      (congrArg read hx).trans (hr _))
  have hb₄ (i : Fin 4) : (fun x : E4 => b₄ i x) =ᵐ[μ] fun x => matrixRead ((a i).1 x) :=
    (read.coeFn_compLpL (a₄ i)).trans ((ha₄ i).mono fun _ hx =>
      (congrArg read hx).trans (hr _))
  have hbj (k i : Fin 4) : (fun x : E4 => bj k i x) =ᵐ[μ] fun x => matrixRead ((a i).2 k x) :=
    (read.coeFn_compLpL ((a i).2 k)).mono fun _ hx => hx.trans (hr _)
  have hn₁₂ (i : Fin 4) : ‖b₁₂ i‖ ≤ B * ‖a₁₂‖ := readLp_norm read _ hBr (norm_le_pi_norm _ i)
  have hn₄ (i : Fin 4) : ‖b₄ i‖ ≤ B * ‖a₄‖ := readLp_norm read _ hBr (norm_le_pi_norm _ i)
  have hnj (k i : Fin 4) : ‖bj k i‖ ≤ B * ‖a‖ :=
    readLp_norm read _ hBr ((norm_le_pi_norm (a i).2 k).trans
      ((norm_snd_le (a i)).trans (norm_le_pi_norm a i)))
  have hR : ∀ᵐ x ∂μ, ReverseGaugeRows (U x) (fun i => A i x) (fun k i => direction (A i) k x)
      (fun i => G.2.1 i x) (fun k i => G.2.2 i k x) (fun i => (a i).1 x)
      (fun k i => (a i).2 k x) :=
    hRows.mono fun _ => the_same_gauge_rows_recover_their_actual_derivatives _ _ _ _ _ _ _
  let P (i : Fin 4) := m.holder 12 gTop (A₁₂ i) - m.holder 12 (b₁₂ i) gTop
  have hP (i : Fin 4) : (fun x : E4 => P i x) =ᵐ[μ] fun x => G.2.1 i x :=
    (sub_read (productLp_read m hm hgTop (hA₁₂ i)) (productLp_read m hm (hb₁₂ i) hgTop)).trans
      (hR.mono fun _ hx => (hx.1 i).symm)
  have hPN (i : Fin 4) : ‖P i‖ ≤ B ^ 4 * D := by
    calc
      ‖P i‖ ≤ ‖m.holder 12 gTop (A₁₂ i)‖ + ‖m.holder 12 (b₁₂ i) gTop‖ := norm_sub_le _ _
      _ ≤ B * B * (B ^ 2 * M) + B * (B * ‖a₁₂‖) * B := add_le_add
        (productLp_norm m _ _ hBm hgBound ((hnA₁₂ i).trans (hScale hB₁₂)))
        (productLp_norm m _ _ hBm (hn₁₂ i) hgBound)
      _ = B ^ 4 * M + B ^ 3 * ‖a₁₂‖ := by
        rw [unit_left_products, unit_right_products]
      _ ≤ B ^ 4 * M + B ^ 4 * ‖a₁₂‖ := add_le_add le_rfl
        (power_factor_le hB (k := 3) (n := 4) (by norm_num) (norm_nonneg a₁₂) le_rfl)
      _ = _ := (mul_add _ _ _).symm
  have hPT (i : Fin 4) : ‖P i‖ ≤ C * D :=
    (hPN i).trans ((power_factor_le hB (k := 4) (n := 7) (by norm_num) hD le_rfl).trans
      (mul_le_mul_of_nonneg_right hCN hD))
  refine ⟨P, hP, (pi_norm_le_iff_of_nonneg (by dsimp [C]; positivity)).2 hPT, ?_⟩
  have hG₀ : ‖G.1‖ ≤ B := (constantLp_bound G.1 zero_le_one
    (hG.mono fun x hx => (le_of_eq (congrArg (fun S : Matrix2 => ‖S‖) hx)).trans
      (unitary_matrix_bound (U x)))).trans (by simpa using hB₃)
  have hG₁ (i : Fin 4) : ‖G.2.1 i‖ ≤ C * T := by
    calc
      _ ≤ ‖P i‖ * volumeCompare := norm_three_from_twelve (P i) (G.2.1 i) (hP i)
      _ ≤ (B ^ 4 * D) * B := mul_le_mul (hPN i) hBC ENNReal.toReal_nonneg (by positivity)
      _ = B ^ 5 * D := by
        rw [show B ^ 5 = B ^ 4 * B by rw [pow_succ], mul_right_comm]
      _ ≤ B ^ 7 * T := power_factor_le hB (k := 5) (n := 7) (by norm_num) hD hDT
      _ ≤ _ := mul_le_mul_of_nonneg_right hCN (le_trans zero_le_one hT₁)
  have hG₂ (k i : Fin 4) : ‖G.2.2 i k‖ ≤ C * T := by
    let x₁ := m.holder 3 (P k) (A₄ i)
    let x₂ := m.holder 3 gTop (J₃ k i)
    let x₃ := m.holder 3 (bj k i) gTop
    let x₄ := m.holder 3 (b₄ i) (P k)
    have hk : G.2.2 i k = x₁ + x₂ - x₃ - x₄ := by
      apply Lp.ext
      have hh := sub_read (sub_read
        (add_read (productLp_read m hm (r := 3) (hP k) (hA₄ i)) (productLp_read m hm (r := 3) hgTop (hJ₃ k i)))
        (productLp_read m hm (r := 3) (hbj k i) hgTop)) (productLp_read m hm (r := 3) (hb₄ i) (hP k))
      filter_upwards [hR, hh] with x hx hy
      exact (hx.2 k i).trans hy.symm
    have h₁ : ‖x₁‖ ≤ B ^ 7 * T := by
      calc
        _ ≤ B * (B ^ 4 * D) * (B ^ 2 * M) :=
          productLp_norm m _ _ hBm (hPN k) ((hnA₄ i).trans (hScale hB₄))
        _ = B ^ 7 * (D * M) := power_products B D M 4 2
        _ ≤ _ := mul_le_mul_of_nonneg_left hTDM (by positivity)
    have h₂ : ‖x₂‖ ≤ B ^ 7 * T := by
      calc
        _ ≤ B * B * (B ^ 2 * M) := productLp_norm m _ _ hBm hgBound ((hnJ₃ k i).trans (hScale hB₃))
        _ = B ^ 4 * M := unit_left_products B M
        _ ≤ _ := power_factor_le hB (k := 4) (n := 7) (by norm_num) hM (hDM.trans hDT)
    have h₃ : ‖x₃‖ ≤ B ^ 7 * T := by
      calc
        _ ≤ B * (B * ‖a‖) * B := productLp_norm m _ _ hBm (hnj k i) hgBound
        _ = B ^ 3 * ‖a‖ := unit_right_products B ‖a‖
        _ ≤ _ := power_factor_le hB (k := 3) (n := 7) (by norm_num) (norm_nonneg a) hTa
    have h₄ : ‖x₄‖ ≤ B ^ 7 * T := by
      calc
        _ ≤ B * (B * ‖a₄‖) * (B ^ 4 * D) := productLp_norm m _ _ hBm (hn₄ i) (hPN k)
        _ = B ^ 6 * (D * ‖a₄‖) := by
          simpa only [pow_one, mul_comm ‖a₄‖ D] using power_products B ‖a₄‖ D 1 4
        _ ≤ _ := power_factor_le hB (k := 6) (n := 7) (by norm_num)
          (mul_nonneg hD (norm_nonneg a₄)) hTD₄
    rw [hk]
    have hsum (z : ℝ) : z + z + z + z = 4 * z := by ring
    calc
      _ ≤ ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖ := norm_add_sub_sub_le x₁ x₂ x₃ x₄
      _ ≤ B ^ 7 * T + B ^ 7 * T + B ^ 7 * T + B ^ 7 * T :=
        add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄
      _ = _ := by rw [hsum, ← mul_assoc]
  have hCT : 0 ≤ C * T := mul_nonneg (by dsimp only [C]; positivity) (le_trans zero_le_one hT₁)
  have hValue : ‖G.1‖ ≤ C * T :=
    hG₀.trans ((show B ≤ B ^ 7 * T by
      simpa using (power_factor_le hB (k := 1) (n := 7) (by norm_num) zero_le_one hT₁)).trans
        (mul_le_mul_of_nonneg_right hCN (le_trans zero_le_one hT₁)))
  rw [Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff]
  exact ⟨hValue, (pi_norm_le_iff_of_nonneg hCT).2 hG₁,
    (pi_norm_le_iff_of_nonneg hCT).2 fun i => (pi_norm_le_iff_of_nonneg hCT).2 fun k => hG₂ k i⟩




theorem the_same_dilation_gauge_family_has_its_uniform_second_jets :
    ExpectedActualSmoothDilationGaugesHaveUniformSecondJets := by
  intro A hA
  obtain ⟨M, hM, hCoef⟩ := the_same_smooth_connection_has_its_uniform_dilation_coefficients A hA
  obtain ⟨C, hC, hJet⟩ := the_same_actual_gauge_has_its_matrix_jet_bound
  refine ⟨C, M, hC, hM, ?_⟩
  intro t G U a a₄ a₁₂ N hN hAn hG ha₄ ha₁₂ hRows
  have hEach (n : ℕ) :
      ∃ P : Fin 4 → Lp Matrix2 12 μ,
        (∀ i, (fun x : E4 => P i x) =ᵐ[μ] fun x => (G n).2.1 i x) ∧
        ‖P‖ ≤ C * (M + ‖a₁₂ n‖) ∧
        ‖G n‖ ≤ C * (1 + (M + ‖a₁₂ n‖) * (1 + M + ‖a₄ n‖) + ‖a n‖) := by
    obtain ⟨hs, hv, hd⟩ := hCoef (t n) (t n).property
    have hAE : ∀ᵐ x ∂μ, (∀ i, ‖dilatedConnection (t n) A i x‖ ≤ M) ∧
        ∀ k i, ‖direction (dilatedConnection (t n) A i) k x‖ ≤ M := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      have hClosed : x ∈ ClosedBall := Metric.ball_subset_closedBall hx
      exact ⟨hv x hClosed, hd x hClosed⟩
    exact hJet (G n) (U n) (dilatedConnection (t n) A) (a n) (a₄ n) (a₁₂ n) M
      hM hs hAE (hG n) (ha₄ n) (ha₁₂ n) (hRows n)
  choose P hP hPBound hGBound using hEach
  refine ⟨P, hP, fun n => ⟨?_, ?_⟩⟩
  · exact (hPBound n).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hAn n).2.2) hC.le)
  · have hD : M + ‖a₁₂ n‖ ≤ M + N := add_le_add le_rfl (hAn n).2.2
    have hE : 1 + M + ‖a₄ n‖ ≤ 1 + M + N := add_le_add le_rfl (hAn n).2.1
    have hDE := mul_le_mul hD hE (by positivity : 0 ≤ 1 + M + ‖a₄ n‖)
      (add_nonneg hM hN)
    exact (hGBound n).trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl hDE) (hAn n).1) hC.le)

local instance : CompactSpace Closed :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)

private theorem continuous_read_is_special_unitary
    (f : C(Closed, Matrix2)) (U : E4 → SU2)
    (h : readClosed f =ᵐ[μ] fun x => (U x : Matrix2)) :
    ∀ x : Closed, f x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  obtain ⟨m, s, d, hm, hs, _, hDiag⟩ := the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  let unit : C(Closed, Matrix2) :=
    ⟨fun x => m (f x) (s (f x)),
      m.continuous₂.comp (f.continuous.prodMk (s.continuous.comp f.continuous))⟩
  let det : C(Closed, ℂ) :=
    ⟨fun x => d (f x) (f x), d.continuous₂.comp (f.continuous.prodMk f.continuous)⟩
  have hUnit : readClosed unit =ᵐ[μ] readClosed (ContinuousMap.const Closed (1 : Matrix2)) := by
    filter_upwards [h, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hb
    have hc : x ∈ ClosedBall := Metric.ball_subset_closedBall hb
    let y : Closed := ⟨x, hc⟩
    have hy : f y = (U x : Matrix2) := by simpa only [readClosed, dite_eq_left hc, y] using hx
    simp only [readClosed, dite_eq_left hc]
    change m (f y) (s (f y)) = 1
    calc
      _ = f y * star (f y) := (hm _ _).trans (congrArg (fun z => f y * z) (hs _))
      _ = _ := by rw [hy]; exact Unitary.mul_star_self_of_mem (U x).property.1
  have hDet : readClosed det =ᵐ[μ] readClosed (ContinuousMap.const Closed (2 : ℂ)) := by
    filter_upwards [h, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hb
    have hc : x ∈ ClosedBall := Metric.ball_subset_closedBall hb
    let y : Closed := ⟨x, hc⟩
    have hy : f y = (U x : Matrix2) := by simpa only [readClosed, dite_eq_left hc, y] using hx
    simp only [readClosed, dite_eq_left hc]
    change d (f y) (f y) = 2
    have hdet : (U x : Matrix2).det = 1 := (U x).property.2
    exact (hDiag _).trans (by rw [hy, hdet, mul_one])
  have hu := the_same_continuous_closed_representative_is_unique Matrix2 unit _ hUnit
  have hd := the_same_continuous_closed_representative_is_unique ℂ det _ hDet
  intro x
  refine Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · have he : m (f x) (s (f x)) = 1 := congrArg (fun F : C(Closed, Matrix2) => F x) hu
    exact (congrArg (fun z => f x * z) (hs _).symm).trans ((hm _ _).symm.trans he)
  · have he : d (f x) (f x) = 2 := congrArg (fun F : C(Closed, ℂ) => F x) hd
    have hTwo : (2 : ℂ) * (f x).det = 2 * 1 := (hDiag _).symm.trans (by simpa using he)
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hTwo

theorem the_same_gauge_jets_have_their_uniform_continuous_representatives :
    ExpectedActualUniformContinuousGaugeRepresentatives := by
  intro G U M hM hG hU
  obtain ⟨C, hC, hRep⟩ := the_same_second_weak_jet_has_its_actual_continuous_representative Matrix2
  have hEach (n : ℕ) : ∃ f : C(Closed, Matrix2),
      (readClosed f =ᵐ[μ] fun x => (G n).1 x) ∧ ‖f‖ ≤ C * ‖G n‖ ∧
      ∀ x y : Closed, ‖f x - f y‖ ≤ C * ‖G n‖ * ‖(x : E4) - (y : E4)‖ ^ (2 / 3 : ℝ) := by
    obtain ⟨f, _, hRead, hNorm, hHolder, _⟩ := hRep (G n) (hG n).1
    exact ⟨f, hRead, hNorm, hHolder⟩
  choose f hf hNorm hHolder using hEach
  refine ⟨f, C, hC, hf, fun n => continuous_read_is_special_unitary (f n) (U n)
    ((hf n).trans (hU n)), ?_, ?_⟩
  · intro n x
    exact (ContinuousMap.norm_coe_le_norm (f n) x).trans
      ((hNorm n).trans (mul_le_mul_of_nonneg_left (hG n).2 hC.le))
  · intro n x y
    exact (hHolder n x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hG n).2 hC.le) (Real.rpow_nonneg (norm_nonneg _) _))



end KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets
