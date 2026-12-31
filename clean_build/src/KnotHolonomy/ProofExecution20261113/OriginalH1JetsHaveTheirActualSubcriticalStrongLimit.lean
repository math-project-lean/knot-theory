import KnotHolonomy.ProofExecution20261113.OriginalUnitBallBoundedFirstJetsHaveTheirActualL4Limits
import KnotHolonomy.ProofExecution20261113.OriginalDifferentPhysicalJetRowsShareTheirActualWeakLimit
import KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualCriticalValues

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4700000

namespace KnotHolonomy.ProofExecution20261113.OriginalH1JetsHaveTheirActualSubcriticalStrongLimit

universe u v

open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 Ball μ TestDerivative)

def WeakL2Row {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (u d : Lp W 2 μ) (i : Fin 4) : Prop :=
  ∀ (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ball →
    (∫ x : E4, φ x • d x ∂μ) = -(∫ x : E4, TestDerivative φ i x • u x ∂μ)

def ExpectedActualH1JetsHaveTheirSubcriticalStrongLimit : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [FiniteDimensional ℝ W],
    ∃ C : ℝ, 0 < C ∧
      ∀ (ι : Type v) [Fintype ι] (u : ℕ → ι → Lp W 2 μ)
        (D : ℕ → ι → Fin 4 → Lp W 2 μ) (M : ℝ),
        0 ≤ M →
        (∀ n j i, WeakL2Row (u n j) (D n j i) i) →
        (∀ n j, ‖u n j‖ + ∑ i : Fin 4, ‖D n j i‖ ≤ M) →
        ∃ (s : ℕ → ℕ) (u₃ : ℕ → ι → Lp W 3 μ) (u₄ : ℕ → ι → Lp W 4 μ)
          (v₂ : ι → Lp W 2 μ) (v₃ : ι → Lp W 3 μ) (v₄ : ι → Lp W 4 μ),
          StrictMono s ∧
          (∀ n j,
            ((fun x : E4 => u₃ n j x) =ᵐ[μ] fun x => u n j x) ∧
            ((fun x : E4 => u₄ n j x) =ᵐ[μ] fun x => u n j x) ∧ ‖u₄ n j‖ ≤ C * M) ∧
          (∀ j,
            ((fun x : E4 => v₃ j x) =ᵐ[μ] fun x => v₂ j x) ∧
            ((fun x : E4 => v₄ j x) =ᵐ[μ] fun x => v₂ j x) ∧ ‖v₄ j‖ ≤ C * M) ∧
          (∀ j, Tendsto (fun n => u (s n) j) atTop (nhds (v₂ j)) ∧
            Tendsto (fun n => u₃ (s n) j) atTop (nhds (v₃ j))) ∧
          (∀ᵐ x ∂μ, ∀ j, Tendsto (fun n => u (s n) j x) atTop (nhds (v₂ j x)))

set_option Elab.async false
set_option maxRecDepth 8192

open OriginalUnitBallBoundedFirstJetsHaveTheirActualL4Limits (V)
open OriginalCompactAdjointSobolevCoulombProduct
  (original_unit_ball_weak_adjoint_first_jets_have_smooth_density_and_critical_bound)
open private toL1 continuous_memLp cont_integrable_ball derivative_norm_le
  continuous_fderiv_norm uniform_l1_approx_totallyBounded from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallBoundedFirstJetsHaveTheirActualL4Limits

local instance : IsFiniteMeasure μ := by
  simpa only [μ] using (MeasureTheory.isFiniteMeasure_restrict.2
    (measure_ball_lt_top (μ := (volume : Measure E4))).ne :
      IsFiniteMeasure ((volume : Measure E4).restrict Ball))

local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private def lower {W : Type u} [NormedAddCommGroup W] {p q : ℝ≥0∞}
    (hpq : p ≤ q) (f : Lp W q μ) : Lp W p μ :=
  ((Lp.memLp f).mono_exponent hpq).toLp f

private lemma lower_ae {W : Type u} [NormedAddCommGroup W] {p q : ℝ≥0∞}
    (hpq : p ≤ q) (f : Lp W q μ) :
    (fun x => lower hpq f x) =ᵐ[μ] fun x => f x :=
  MemLp.coeFn_toLp _

private lemma lower_dist_le {W : Type u} [NormedAddCommGroup W] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) (f g : Lp W q μ) :
    dist (lower hpq f) (lower hpq g) ≤
      (μ univ ^ (1 / p.toReal - 1 / q.toReal)).toReal * dist f g := by
  rw [Lp.dist_def, Lp.dist_def]
  have he := eLpNorm_congr_ae (p := p) ((lower_ae hpq f).sub (lower_ae hpq g))
  change (eLpNorm (⇑(lower hpq f) - ⇑(lower hpq g)) p μ) =
    eLpNorm (⇑f - ⇑g) p μ at he
  rw [he, mul_comm, ← ENNReal.toReal_mul]
  have hfin := ((Lp.memLp f).sub (Lp.memLp g)).eLpNorm_ne_top
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq
    ((Lp.aestronglyMeasurable f).sub (Lp.aestronglyMeasurable g))
  have hμ₀ : μ univ ≠ 0 := by
    simpa only [μ, Measure.restrict_apply_univ] using
      (Metric.isOpen_ball.measure_pos (volume : Measure E4)
        ⟨0, Metric.mem_ball_self (ε := 1) zero_lt_one⟩).ne'
  have hμ : μ univ ^ (1 / p.toReal - 1 / q.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero hμ₀ (measure_ne_top μ _)
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hfin hμ) h

private lemma continuous_lower {W : Type u} [NormedAddCommGroup W] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    Continuous (lower (W := W) hpq) :=
  (LipschitzWith.of_dist_le_mul (K := (μ univ ^ (1 / p.toReal - 1 / q.toReal)).toNNReal)
    (fun f g => lower_dist_le hpq f g)).continuous

private abbrev D (F : E4 → V) (i : Fin 4) (x : E4) : V :=
  fderiv ℝ F x (S4StereographicMetric.basis i)

private abbrev volumeFactor : ℝ := (μ univ ^ (1 / 2 : ℝ)).toReal

private lemma integral_norm_le_lp2 {F : E4 → V} (hF : MemLp F 2 μ) :
    (∫ x, ‖F x‖ ∂μ) ≤ volumeFactor * ‖hF.toLp F‖ := by
  rw [← lpNorm_one_eq_integral_norm hF.aestronglyMeasurable, ← toReal_eLpNorm, Lp.norm_toLp]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hF.aestronglyMeasurable
  have hV : μ univ ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _)
  have he : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal : ℝ) = 1 / 2 := by norm_num
  rw [he] at h
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top hF.eLpNorm_ne_top hV) h
  simpa only [ENNReal.toReal_mul, mul_comm, volumeFactor] using h'

private lemma tendsto_lp2 {F : ℕ → E4 → V} {a : Lp V 2 μ}
    (hF : ∀ k, MemLp (F k) 2 μ)
    (h : Tendsto (fun k => eLpNorm (fun x => F k x - a x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => (hF k).toLp (F k)) atTop (𝓝 a) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  exact h.congr fun k => (eLpNorm_congr_ae
    ((hF k).coeFn_toLp.sub (Filter.EventuallyEq.rfl (f := ⇑a)))).symm

private def AdjointSmoothCore (a : Lp V 2 μ) (d : Fin 4 → Lp V 2 μ) : Prop :=
  ∃ F : ℕ → E4 → V,
    (∀ k, ContDiff ℝ ∞ (F k) ∧ HasCompactSupport (F k)) ∧
    Tendsto (fun k => eLpNorm (fun x => F k x - a x) 2 μ) atTop (𝓝 0) ∧
    ∀ i : Fin 4, Tendsto (fun k => eLpNorm (fun x => D (F k) i x - d i x) 2 μ) atTop (𝓝 0)

private theorem actual_adjoint_core_and_four_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Lp V 2 μ) (d : Fin 4 → Lp V 2 μ),
      (∀ i, WeakL2Row a (d i) i) →
      ∃ b : Lp V 4 μ, ((fun x : E4 => b x) =ᵐ[μ] fun x => a x) ∧
        ‖b‖ ≤ C * (‖a‖ + ∑ i : Fin 4, ‖d i‖) ∧ AdjointSmoothCore a d := by
  have supplied := original_unit_ball_weak_adjoint_first_jets_have_smooth_density_and_critical_bound
    (2 : ℝ) (by norm_num) (by norm_num)
  dsimp only at supplied
  rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num,
    show ENNReal.ofReal (4 * 2 / (4 - 2) : ℝ) = 4 by norm_num] at supplied
  obtain ⟨C, hC, hCore⟩ := supplied
  refine ⟨C, hC, fun a d hWeak => ?_⟩
  obtain ⟨h4, hBound, hSmooth⟩ := hCore a d (fun ψ hψ hK hB i => hWeak i ψ hψ hK hB)
  refine ⟨h4.toLp _, h4.coeFn_toLp, ?_, hSmooth⟩
  rw [Lp.norm_toLp]
  exact hBound

private lemma approx_bounds {u : Lp V 2 μ} {g : Fin 4 → Lp V 2 μ} {M : ℝ}
    (hbd : ‖u‖ + ∑ i : Fin 4, ‖g i‖ ≤ M)
    (hs : AdjointSmoothCore u g)
    {η : ℝ} (hη : 0 < η) :
    ∃ (F : E4 → V) (hF : ContDiff ℝ ∞ F), HasCompactSupport F ∧
      (∫ x, ‖F x‖ ∂μ) ≤ volumeFactor * (M + 5) ∧
      (∫ x, ‖fderiv ℝ F x‖ ∂μ) ≤ volumeFactor * (M + 5) ∧
      dist (lower (by norm_num : (1 : ℝ≥0∞) ≤ 2) u) (toL1 F hF.continuous) < η := by
  obtain ⟨F, hF, hv, hg⟩ := hs
  let F₂ (k : ℕ) := (continuous_memLp (hF k).1.continuous 2).toLp (F k)
  have hc (k : ℕ) : Continuous (fderiv ℝ (F k)) := (hF k).1.continuous_fderiv (by norm_num)
  have hdc (i : Fin 4) (k : ℕ) : Continuous (D (F k) i) :=
    (hc k).clm_apply continuous_const
  let D₂ (i : Fin 4) (k : ℕ) := (continuous_memLp (hdc i k) 2).toLp (D (F k) i)
  have hFV : Tendsto F₂ atTop (𝓝 u) := tendsto_lp2 _ hv
  have hFD (i : Fin 4) : Tendsto (D₂ i) atTop (𝓝 (g i)) := tendsto_lp2 _ (hg i)
  let hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hvlower (k : ℕ) : lower hp (F₂ k) = toL1 (F k) (hF k).1.continuous :=
    Lp.ext ((lower_ae hp (F₂ k)).trans ((MemLp.coeFn_toLp _).trans (MemLp.coeFn_toLp _).symm))
  have h1lim : Tendsto (fun k => toL1 (F k) (hF k).1.continuous) atTop (𝓝 (lower hp u)) := by
    simpa only [Function.comp_def, hvlower] using
      ((continuous_lower hp).tendsto u).comp hFV
  have h1ev : ∀ᶠ k in atTop, dist (lower hp u) (toL1 (F k) (hF k).1.continuous) < η := by
    filter_upwards [((tendsto_order.mp (tendsto_iff_dist_tendsto_zero.mp h1lim)).2 η hη)]
      with k hk using (dist_comm _ _).trans_lt hk
  have hFev : ∀ᶠ k in atTop, dist (F₂ k) u < 1 :=
    (tendsto_order.mp (tendsto_iff_dist_tendsto_zero.mp hFV)).2 _ zero_lt_one
  have hDev : ∀ᶠ k in atTop, ∀ i : Fin 4, dist (D₂ i k) (g i) < 1 := by
    rw [Filter.eventually_all]
    intro i
    exact (tendsto_order.mp (tendsto_iff_dist_tendsto_zero.mp (hFD i))).2 _ zero_lt_one
  obtain ⟨k, hk, hvk, hdk⟩ := (h1ev.and (hFev.and hDev)).exists
  have hJ : 0 ≤ volumeFactor := ENNReal.toReal_nonneg
  have hFu : ‖F₂ k‖ ≤ ‖u‖ + 1 := by
    have hh := norm_sub_norm_le (F₂ k) u
    have he : -F₂ k + u = -(F₂ k - u) := by abel
    rw [Lp.dist_eq_norm, he, Lp.norm_neg] at hvk
    linarith
  have hDg (i : Fin 4) : ‖D₂ i k‖ ≤ ‖g i‖ + 1 := by
    have hh := norm_sub_norm_le (D₂ i k) (g i)
    have hi := hdk i
    have he : -D₂ i k + g i = -(D₂ i k - g i) := by abel
    rw [Lp.dist_eq_norm, he, Lp.norm_neg] at hi
    linarith
  have hu : ‖u‖ ≤ M := (le_add_of_nonneg_right
    (Finset.sum_nonneg (fun i _ => norm_nonneg (g i)))).trans hbd
  have hsum : (∑ i : Fin 4, ‖g i‖) ≤ M := (le_add_of_nonneg_left (norm_nonneg u)).trans hbd
  refine ⟨F k, (hF k).1, (hF k).2, ?_, ?_, hk⟩
  · exact (integral_norm_le_lp2 _).trans
      (mul_le_mul_of_nonneg_left (hFu.trans (by linarith)) hJ)
  · calc
      (∫ x, ‖fderiv ℝ (F k) x‖ ∂μ) ≤ ∫ x, ∑ i : Fin 4, ‖D (F k) i x‖ ∂μ :=
        integral_mono (cont_integrable_ball (continuous_fderiv_norm (hF k).1))
          (integrable_finsetSum _ (fun i _ => cont_integrable_ball (hdc i k).norm))
          (fun x => derivative_norm_le (fderiv ℝ (F k) x))
      _ = ∑ i : Fin 4, ∫ x, ‖D (F k) i x‖ ∂μ :=
        integral_finsetSum _ (fun i _ => cont_integrable_ball (hdc i k).norm)
      _ ≤ ∑ i : Fin 4, volumeFactor * (‖g i‖ + 1) :=
        Finset.sum_le_sum fun i _ => (integral_norm_le_lp2 _).trans
          (mul_le_mul_of_nonneg_left (hDg i) hJ)
      _ = volumeFactor * ((∑ i : Fin 4, ‖g i‖) + 4) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        norm_num
      _ ≤ volumeFactor * (M + 5) := mul_le_mul_of_nonneg_left (by linarith) hJ


private theorem adjoint_lower_totallyBounded (a : ℕ → Lp V 2 μ)
    (d : ℕ → Fin 4 → Lp V 2 μ) (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ n, ‖a n‖ + ∑ i : Fin 4, ‖d n i‖ ≤ M)
    (hSmooth : ∀ n, AdjointSmoothCore (a n) (d n)) :
    TotallyBounded (Set.range fun n => lower (by norm_num : (1 : ℝ≥0∞) ≤ 2) (a n)) := by
  apply uniform_l1_approx_totallyBounded (K := volumeFactor * (M + 5))
    (mul_nonneg ENNReal.toReal_nonneg (by linarith))
  intro η hη n
  exact approx_bounds (hBound n) (hSmooth n) hη

open OriginalDifferentPhysicalJetRowsShareTheirActualWeakLimit
  (HilbertCoordinates the_same_actual_finite_dimensional_physical_rows_have_their_coordinate_reads)
open private compact_test_bound test_derivative_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry

private theorem mapped_test_integral {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (A : W →L[ℝ] V) (f : Lp W 2 μ) (ψ : E4 → ℝ)
    (hψ : Continuous ψ) (hK : HasCompactSupport ψ) :
    (∫ x : E4, ψ x • A.compLpL 2 μ f x ∂μ) = A (∫ x : E4, ψ x • f x ∂μ) := by
  obtain ⟨M, _, hBound⟩ := compact_test_bound ψ hψ hK
  have hInt := memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent
    (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hProduct : Integrable (fun x : E4 => ψ x • f x) μ :=
    hInt.bdd_smul M hψ.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hBound x)
  calc
    (∫ x : E4, ψ x • A.compLpL 2 μ f x ∂μ) = ∫ x : E4, A (ψ x • f x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [A.coeFn_compLpL f] with x hx
      rw [hx, map_smul]
    _ = A (∫ x : E4, ψ x • f x ∂μ) := A.integral_comp_comm hProduct

private theorem mapped_weak_l2 {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (A : W →L[ℝ] V) {a d : Lp W 2 μ} {i : Fin 4}
    (h : WeakL2Row a d i) :
    WeakL2Row (A.compLpL 2 μ a) (A.compLpL 2 μ d) i := by
  intro ψ hψ hK hB
  rw [mapped_test_integral A d ψ hψ.continuous hK,
    mapped_test_integral A a (TestDerivative ψ i)
      (test_derivative_smooth hψ i).continuous (hK.fderiv_apply ℝ _),
    h ψ hψ hK hB, map_neg]

private structure CoordinateRows (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] where
  read : Fin (Module.finrank ℝ W) → W →L[ℝ] V
  restore : Fin (Module.finrank ℝ W) → V →L[ℝ] W
  reconstruct : ∀ w : W, ∑ i, restore i (read i w) = w

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2 mem_su2)
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors (SU2Model)
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate InnerProductSpace

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 150000 in
private def matrixOperator (M : Matrix2) : SU2Model →L[ℂ] SU2Model :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) M

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 150000 in
private theorem matrixOperator_skew (M : su2) :
    star (matrixOperator (M : Matrix2)) = -matrixOperator (M : Matrix2) := by
  have h := (mem_su2 (M : Matrix2)).mp M.property
  change star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (M : Matrix2)) = -Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) (M : Matrix2)
  rw [← map_star, Matrix.star_eq_conjTranspose, h.1, map_neg]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 150000 in
private theorem matrixOperator_trace (M : su2) :
    LinearMap.trace ℂ SU2Model (matrixOperator (M : Matrix2)).toLinearMap = 0 := by
  have h := (mem_su2 (M : Matrix2)).mp M.property
  unfold matrixOperator
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  simpa using h.2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 150000 in
private theorem actual_adjoint_of_su2 (M : su2) :
    ∃ z : V, (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model) z.val =
      matrixOperator (M : Matrix2) := by
  let T := matrixOperator (M : Matrix2)
  let e := ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model
  let A : ASDAdjoint.FrobeniusEnd SU2Model := e.symm T
  have hRead : ASDAdjoint.FrobeniusEnd.toEnd SU2Model A = T := e.apply_symm_apply T
  have hA : A ∈ ASDAdjoint.adjointSubmodule SU2Model := by
    constructor
    · change star (ASDAdjoint.FrobeniusEnd.toEnd SU2Model A) =
        -(ASDAdjoint.FrobeniusEnd.toEnd SU2Model A)
      rw [hRead]
      exact matrixOperator_skew M
    · change LinearMap.trace ℂ SU2Model (ASDAdjoint.FrobeniusEnd.toEnd SU2Model A).toLinearMap = 0
      rw [hRead]
      exact matrixOperator_trace M
  exact ⟨⟨A, hA⟩, hRead⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 150000 in
private theorem actual_v_line :
    ∃ (z : V) (take : V →L[ℝ] ℝ), ∀ t : ℝ, take (t • z) = t := by
  let p : SU2HilbertTrace.HilbertSU2 := WithLp.toLp 2 ((1 : ℝ), (0 : ℂ))
  let M : su2 := SU2HilbertTrace.toActual p
  obtain ⟨z, hz⟩ := actual_adjoint_of_su2 M
  have hz₀ : z ≠ 0 := by
    intro h
    have hT : matrixOperator (M : Matrix2) = 0 := by simpa [h] using hz.symm
    have hM0 : (M : Matrix2) = 0 :=
      Matrix.toEuclideanCLM.injective (hT.trans (map_zero _).symm)
    have hsub : M = 0 := Subtype.ext hM0
    have hp : p = 0 := SU2HilbertTrace.toActual.injective (hsub.trans (map_zero _).symm)
    have h1 := congrArg (fun q : SU2HilbertTrace.HilbertSU2 => (WithLp.ofLp q).1) hp
    simp [p] at h1
  let take : V →L[ℝ] ℝ := (‖z‖ ^ 2)⁻¹ • innerSL ℝ z
  refine ⟨z, take, fun t => ?_⟩
  change (‖z‖ ^ 2)⁻¹ * inner ℝ z (t • z) = t
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.mpr hz₀]


private theorem actual_coordinates (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Nonempty (CoordinateRows W) := by
  classical
  obtain ⟨e, _, _, _⟩ := the_same_actual_finite_dimensional_physical_rows_have_their_coordinate_reads W
  obtain ⟨z, take, take_line⟩ := actual_v_line
  let coord (i : Fin (Module.finrank ℝ W)) : W →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin (Module.finrank ℝ W) => ℝ) i).comp e.toContinuousLinearMap
  let basisVec (i : Fin (Module.finrank ℝ W)) : W := e.symm (EuclideanSpace.single i 1)
  let read (i : Fin (Module.finrank ℝ W)) : W →L[ℝ] V :=
    (ContinuousLinearMap.toSpanSingleton ℝ z).comp (coord i)
  let restore (i : Fin (Module.finrank ℝ W)) : V →L[ℝ] W := take.smulRight (basisVec i)
  refine ⟨⟨read, restore, fun w => ?_⟩⟩
  have hterm (i : Fin (Module.finrank ℝ W)) : e (restore i (read i w)) =
      (e w i) • EuclideanSpace.single i 1 := by
    change e (take (coord i w • z) • basisVec i) = _
    rw [take_line, map_smul]
    simp [coord, basisVec]
  apply e.injective
  rw [map_sum]
  ext j
  simp [hterm, Pi.single_apply]

private def reconstructLp {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Q : CoordinateRows W) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Fin (Module.finrank ℝ W) → Lp V p μ) : Lp W p μ :=
  ∑ i, (Q.restore i).compLpL p μ (f i)

private theorem reconstruct_ae {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Q : CoordinateRows W) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Fin (Module.finrank ℝ W) → Lp V p μ) (a : E4 → W)
    (h : ∀ i, (fun x : E4 => f i x) =ᵐ[μ] fun x => Q.read i (a x)) :
    (fun x : E4 => reconstructLp Q f x) =ᵐ[μ] a := by
  have hCoord : ∀ᵐ x ∂μ, ∀ i, (Q.restore i).compLpL p μ (f i) x =
      Q.restore i (Q.read i (a x)) :=
    ae_all_iff.mpr fun i => ((Q.restore i).coeFn_compLpL (f i)).trans ((h i).fun_comp _)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun i => (Q.restore i).compLpL p μ (f i)), hCoord] with x hx hCoordx
  rw [Finset.sum_apply] at hx
  rw [show reconstructLp Q f x = ∑ i, (Q.restore i).compLpL p μ (f i) x from hx]
  simpa only [hCoordx] using Q.reconstruct (a x)

private theorem norm_read_jet_le {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : W →L[ℝ] V) {a : Lp W 2 μ} {d : Fin 4 → Lp W 2 μ} {M : ℝ}
    (h : ‖a‖ + ∑ i : Fin 4, ‖d i‖ ≤ M) :
    ‖A.compLpL 2 μ a‖ + ∑ i : Fin 4, ‖A.compLpL 2 μ (d i)‖ ≤ ‖A‖ * M := by
  calc
    _ ≤ ‖A‖ * ‖a‖ + ∑ i : Fin 4, ‖A‖ * ‖d i‖ :=
      add_le_add (A.norm_compLp_le a) (Finset.sum_le_sum fun i _ => A.norm_compLp_le (d i))
    _ = ‖A‖ * (‖a‖ + ∑ i : Fin 4, ‖d i‖) := by rw [mul_add, Finset.mul_sum]
    _ ≤ ‖A‖ * M := mul_le_mul_of_nonneg_left h A.opNorm_nonneg

private lemma interpolate_one_three_four {W : Type u} [NormedAddCommGroup W]
    {f : E4 → W} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 3 μ ≤ (eLpNorm f 1 μ) ^ (1 / 9 : ℝ) *
      (eLpNorm f 4 μ) ^ (8 / 9 : ℝ) := by
  let w : E4 → ℝ≥0∞ := fun x => ‖f x‖ₑ
  have hw : AEMeasurable w μ := hf.enorm
  have hpq : (3 : ℝ).HolderConjugate (3 / 2 : ℝ) :=
    Real.holderConjugate_iff.mpr (by norm_num)
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (f := fun x => w x ^ (1 / 3 : ℝ)) (g := fun x => w x ^ (8 / 3 : ℝ))
    (hw.pow_const _) (hw.pow_const _)
  have hmul (x : E4) : w x ^ (1 / 3 : ℝ) * w x ^ (8 / 3 : ℝ) = w x ^ (3 : ℝ) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have hleft (x : E4) : (w x ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = w x ^ (1 : ℝ) := by
    rw [← ENNReal.rpow_mul]
    norm_num
  have hright (x : E4) : (w x ^ (8 / 3 : ℝ)) ^ (3 / 2 : ℝ) = w x ^ (4 : ℝ) := by
    rw [← ENNReal.rpow_mul]
    norm_num
  simp only [Pi.mul_apply, hmul, hleft, hright] at hH
  have hr := ENNReal.rpow_le_rpow hH (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hr
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf,
    eLpNorm_eq_lintegral_rpow_enorm_toReal one_ne_zero ENNReal.one_ne_top hf,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  dsimp only [w] at hr
  norm_num at hr ⊢
  exact hr

private lemma strong_three_from_one {W : Type u} [NormedAddCommGroup W] [CompleteSpace W]
    (a : ℕ → Lp W 2 μ) (a₄ : ℕ → Lp W 4 μ) {B : ℝ}
    (h4 : ∀ n, (fun x : E4 => a₄ n x) =ᵐ[μ] fun x => a n x)
    (hBound : ∀ n, ‖a₄ n‖ ≤ B) (s : ℕ → ℕ)
    (hS : CauchySeq (fun n => lower (by norm_num : (1 : ℝ≥0∞) ≤ 2) (a (s n)))) :
    ∃ v₃ : Lp W 3 μ,
      Tendsto (fun n => lower (by norm_num : (3 : ℝ≥0∞) ≤ 4) (a₄ (s n))) atTop (𝓝 v₃) := by
  let a₁ (n : ℕ) : Lp W 1 μ := lower (by norm_num : (1 : ℝ≥0∞) ≤ 2) (a n)
  let a₃ (n : ℕ) : Lp W 3 μ := lower (by norm_num : (3 : ℝ≥0∞) ≤ 4) (a₄ n)
  let K := ENNReal.ofReal B
  have h1 (n : ℕ) : (fun x : E4 => a₁ n x) =ᵐ[μ] fun x => a₄ n x :=
    (lower_ae _ _).trans (h4 n).symm
  have h3 (n : ℕ) : (fun x : E4 => a₃ n x) =ᵐ[μ] fun x => a₄ n x := lower_ae _ _
  have hEnorm (n : ℕ) : eLpNorm (⇑(a₄ n)) 4 μ ≤ K := by
    rw [← ENNReal.ofReal_toReal (Lp.memLp (a₄ n)).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (hBound n)
  have hbound (m n : ℕ) : dist (a₃ m) (a₃ n) ≤
      dist (a₁ m) (a₁ n) ^ (1 / 9 : ℝ) * (K + K).toReal ^ (8 / 9 : ℝ) := by
    let f : E4 → W := ⇑(a₄ m) - ⇑(a₄ n)
    have hf : MemLp f 4 μ := (Lp.memLp (a₄ m)).sub (Lp.memLp (a₄ n))
    have hexp : eLpNorm f 4 μ ≤ K + K :=
      (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans (add_le_add (hEnorm m) (hEnorm n))
    have hh : eLpNorm f 3 μ ≤ eLpNorm f 1 μ ^ (1 / 9 : ℝ) * (K + K) ^ (8 / 9 : ℝ) :=
      (interpolate_one_three_four hf.aestronglyMeasurable).trans
        (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hexp (by norm_num)) zero_le)
    have hfin : eLpNorm f 1 μ ≠ ⊤ := (hf.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 4)).eLpNorm_ne_top
    have hK : K ≠ ⊤ := ENNReal.ofReal_ne_top
    have hh' := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.add_ne_top.mpr ⟨hK, hK⟩))) hh
    rw [Lp.dist_def, Lp.dist_def, eLpNorm_congr_ae ((h3 m).sub (h3 n)),
      eLpNorm_congr_ae ((h1 m).sub (h1 n))]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_rpow, f] using hh'
  rw [cauchySeq_iff_tendsto_dist_atTop_0] at hS
  have ht : Tendsto (fun k : ℕ × ℕ => dist (a₁ (s k.1)) (a₁ (s k.2)) ^ (1 / 9 : ℝ) *
      (K + K).toReal ^ (8 / 9 : ℝ)) atTop (𝓝 0) := by
    have h := (hS.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 9))).mul_const
      ((K + K).toReal ^ (8 / 9 : ℝ))
    simpa only [Real.zero_rpow (by norm_num : (1 / 9 : ℝ) ≠ 0), zero_mul] using h
  have hc : CauchySeq (fun n => a₃ (s n)) :=
    cauchySeq_iff_tendsto_dist_atTop_0.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds ht (fun _ => dist_nonneg) (fun k => hbound (s k.1) (s k.2)))
  exact cauchySeq_tendsto_of_complete hc

private theorem four_limit_read {W : Type u} [NormedAddCommGroup W]
    (a : ℕ → Lp W 4 μ) (v : Lp W 2 μ) {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ n, ‖a n‖ ≤ B)
    (hPointwise : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 (v x))) :
    ∃ v₄ : Lp W 4 μ, ((fun x : E4 => v₄ x) =ᵐ[μ] fun x => v x) ∧ ‖v₄‖ ≤ B := by
  have hLe (n : ℕ) : eLpNorm (⇑(a n)) 4 μ ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal (Lp.memLp (a n)).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (hBound n)
  have hLim : eLpNorm (⇑v) 4 μ ≤ ENNReal.ofReal B := by
    calc
      _ ≤ liminf (fun n => eLpNorm (⇑(a n)) 4 μ) atTop :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => Lp.aestronglyMeasurable (a n)) _
          (Lp.aestronglyMeasurable v) hPointwise
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal B) atTop :=
        liminf_le_liminf (Filter.Eventually.of_forall hLe) (by isBoundedDefault) (by isBoundedDefault)
      _ = _ := by rw [liminf_const]
  have hMem : MemLp (⇑v) 4 μ := lt_of_le_of_lt hLim ENNReal.ofReal_lt_top
  refine ⟨hMem.toLp _, hMem.coeFn_toLp, ?_⟩
  rw [Lp.norm_toLp, ← ENNReal.toReal_ofReal hB]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hLim

private theorem actual_joint_four_reps_and_one_subsequence
    (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [FiniteDimensional ℝ W] :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type v) [Fintype ι]
      (u : ℕ → ι → Lp W 2 μ) (D : ℕ → ι → Fin 4 → Lp W 2 μ) (M : ℝ), 0 ≤ M →
      (∀ n j i, WeakL2Row (u n j) (D n j i) i) →
      (∀ n j, ‖u n j‖ + ∑ i : Fin 4, ‖D n j i‖ ≤ M) →
      ∃ (s : ℕ → ℕ) (u₄ : ℕ → ι → Lp W 4 μ), StrictMono s ∧
        (∀ n j, ((fun x : E4 => u₄ n j x) =ᵐ[μ] fun x => u n j x) ∧ ‖u₄ n j‖ ≤ C * M) ∧
        (∀ j, CauchySeq (fun n => lower (by norm_num : (1 : ℝ≥0∞) ≤ 2) (u (s n) j))) := by
  classical
  obtain ⟨Q⟩ := actual_coordinates W
  obtain ⟨C₀, hC₀, hCore⟩ := actual_adjoint_core_and_four_bound
  let I := Fin (Module.finrank ℝ W)
  let A : ℝ := ∑ k : I, ‖Q.restore k‖ * (C₀ * ‖Q.read k‖)
  have hA : 0 ≤ A := Finset.sum_nonneg fun k _ =>
    mul_nonneg (Q.restore k).opNorm_nonneg (mul_nonneg hC₀.le (Q.read k).opNorm_nonneg)
  refine ⟨1 + A, by linarith, ?_⟩
  intro ι _ u D M hM hWeak hBound
  let a (n : ℕ) (j : ι) (k : I) : Lp V 2 μ := (Q.read k).compLpL 2 μ (u n j)
  let d (n : ℕ) (j : ι) (k : I) (i : Fin 4) : Lp V 2 μ :=
    (Q.read k).compLpL 2 μ (D n j i)
  have hJetBound (n : ℕ) (j : ι) (k : I) :
      ‖a n j k‖ + ∑ i : Fin 4, ‖d n j k i‖ ≤ ‖Q.read k‖ * M :=
    norm_read_jet_le (Q.read k) (hBound n j)
  have hBuilt (n : ℕ) (j : ι) (k : I) :
      ∃ b : Lp V 4 μ, ((fun x : E4 => b x) =ᵐ[μ] fun x => a n j k x) ∧
        ‖b‖ ≤ C₀ * (‖Q.read k‖ * M) ∧ AdjointSmoothCore (a n j k) (d n j k) := by
    obtain ⟨b, hRep, hNorm, hSmooth⟩ :=
      hCore (a n j k) (d n j k) (fun i => mapped_weak_l2 (Q.read k) (hWeak n j i))
    exact ⟨b, hRep, hNorm.trans (mul_le_mul_of_nonneg_left (hJetBound n j k) hC₀.le), hSmooth⟩
  choose b hRep hNorm hSmooth using hBuilt
  let u₄ (n : ℕ) (j : ι) : Lp W 4 μ := reconstructLp Q (b n j)
  have hRead₄ (n : ℕ) (j : ι) : (fun x : E4 => u₄ n j x) =ᵐ[μ] fun x => u n j x :=
    reconstruct_ae Q _ _ fun k => (hRep n j k).trans ((Q.read k).coeFn_compLpL (u n j))
  have hNorm₄ (n : ℕ) (j : ι) : ‖u₄ n j‖ ≤ (1 + A) * M := by
    calc
      _ ≤ ∑ k : I, ‖(Q.restore k).compLpL 4 μ (b n j k)‖ := norm_sum_le _ _
      _ ≤ ∑ k : I, ‖Q.restore k‖ * (C₀ * (‖Q.read k‖ * M)) :=
        Finset.sum_le_sum fun k _ => ((Q.restore k).norm_compLp_le _).trans
          (mul_le_mul_of_nonneg_left (hNorm n j k) (Q.restore k).opNorm_nonneg)
      _ = A * M := by
        unfold A
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hM
  let hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  let f (n : ℕ) (jk : ι × I) : Lp V 1 μ := lower hp (a n jk.1 jk.2)
  let K (jk : ι × I) := closure (Set.range fun n => f n jk)
  have hK (jk : ι × I) : IsCompact (K jk) := by
    have hTB : TotallyBounded (Set.range fun n => f n jk) :=
      adjoint_lower_totallyBounded (fun n => a n jk.1 jk.2) (fun n => d n jk.1 jk.2)
        (‖Q.read jk.2‖ * M) (mul_nonneg (Q.read jk.2).opNorm_nonneg hM)
        (fun n => hJetBound n jk.1 jk.2) (fun n => hSmooth n jk.1 jk.2)
    exact (totallyBounded_closure.mpr hTB).isCompact_of_isClosed isClosed_closure
  have hIn (n : ℕ) : f n ∈ Set.pi Set.univ K := by
    intro jk _
    exact subset_closure (Set.mem_range_self n)
  obtain ⟨z, _, s, hs, hSub⟩ := (isCompact_univ_pi hK).tendsto_subseq hIn
  have hRead₁ (n : ℕ) (j : ι) :
      reconstructLp Q (fun k : I => f n (j, k)) = lower hp (u n j) := by
    apply Lp.ext
    exact (reconstruct_ae Q _ _ fun k => (lower_ae hp (a n j k)).trans
      ((Q.read k).coeFn_compLpL (u n j))).trans (lower_ae hp (u n j)).symm
  refine ⟨s, u₄, hs, fun n j => ⟨hRead₄ n j, hNorm₄ n j⟩, fun j => ?_⟩
  have hReconstructed :
      Tendsto (fun n => reconstructLp Q (fun k : I => f (s n) (j, k))) atTop
        (𝓝 (reconstructLp Q (fun k : I => z (j, k)))) := by
    unfold reconstructLp
    refine tendsto_finsetSum _ (fun k _ => ?_)
    have hk := ((continuous_apply (j, k)).tendsto z).comp hSub
    have h := ((Q.restore k).compLpL 1 μ).continuous.tendsto (z (j, k))
    exact h.comp hk
  simpa only [hRead₁] using hReconstructed.cauchySeq

private theorem one_subsequence_pointwise {W : Type u} [NormedAddCommGroup W]
    {ι : Type v} [Fintype ι] (u : ℕ → ι → Lp W 2 μ) (v₂ : ι → Lp W 2 μ)
    (h : ∀ j, Tendsto (fun n => u n j) atTop (𝓝 (v₂ j))) :
    ∃ t : ℕ → ℕ, StrictMono t ∧
      ∀ᵐ x ∂μ, ∀ j, Tendsto (fun n => u (t n) j x) atTop (𝓝 (v₂ j x)) := by
  classical
  have hFinite (S : Finset ι) : ∃ t : ℕ → ℕ, StrictMono t ∧
      ∀ᵐ x ∂μ, ∀ j ∈ S, Tendsto (fun n => u (t n) j x) atTop (𝓝 (v₂ j x)) := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨id, fun _ _ hab => hab, Filter.Eventually.of_forall fun _ _ hj => (Finset.notMem_empty _ hj).elim⟩
    | @insert j S hj ih =>
      obtain ⟨r, hr, hR⟩ := ih
      obtain ⟨t, ht, hT⟩ :=
        (tendstoInMeasure_of_tendsto_Lp ((h j).comp hr.tendsto_atTop)).exists_seq_tendsto_ae
      refine ⟨r ∘ t, hr.comp ht, ?_⟩
      filter_upwards [hR, hT] with x hx hy
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hy
      · exact (hx k hk).comp ht.tendsto_atTop
  obtain ⟨t, ht, hT⟩ := hFinite Finset.univ
  exact ⟨t, ht, hT.mono fun _ hx j => hx j (Finset.mem_univ j)⟩

set_option maxHeartbeats 12000000 in
theorem the_same_h1_jets_have_their_actual_subcritical_strong_limit :
    ExpectedActualH1JetsHaveTheirSubcriticalStrongLimit.{u,v} := by
  intro W _ _ _ _
  obtain ⟨C, hC, hCommon⟩ := actual_joint_four_reps_and_one_subsequence.{u,v} W
  refine ⟨C, hC, ?_⟩
  intro ι _ u D M hM hWeak hBound
  obtain ⟨r, u₄, hr, hu₄, hOne⟩ := hCommon ι u D M hM hWeak hBound
  let hp₃ : (3 : ℝ≥0∞) ≤ 4 := by norm_num
  let hp₂ : (2 : ℝ≥0∞) ≤ 3 := by norm_num
  let u₃ (n : ℕ) (j : ι) : Lp W 3 μ := lower hp₃ (u₄ n j)
  have hu₃ (n : ℕ) (j : ι) : (fun x : E4 => u₃ n j x) =ᵐ[μ] fun x => u n j x :=
    (lower_ae hp₃ (u₄ n j)).trans (hu₄ n j).1
  have hThree (j : ι) : ∃ v₃ : Lp W 3 μ,
      Tendsto (fun n => u₃ (r n) j) atTop (𝓝 v₃) :=
    strong_three_from_one (fun n => u n j) (fun n => u₄ n j)
      (fun n => (hu₄ n j).1) (fun n => (hu₄ n j).2) r (hOne j)
  choose v₃ hV₃ using hThree
  let v₂ (j : ι) : Lp W 2 μ := lower hp₂ (v₃ j)
  have hLower (n : ℕ) (j : ι) : lower hp₂ (u₃ n j) = u n j :=
    Lp.ext ((lower_ae hp₂ (u₃ n j)).trans (hu₃ n j))
  have hV₂ (j : ι) : Tendsto (fun n => u (r n) j) atTop (𝓝 (v₂ j)) := by
    have h := ((continuous_lower hp₂).tendsto (v₃ j)).comp (hV₃ j)
    simpa only [Function.comp_def, hLower] using h
  obtain ⟨t, ht, hPointwise⟩ := one_subsequence_pointwise (fun n => u (r n)) v₂ hV₂
  let s := r ∘ t
  have hFourLimit (j : ι) : ∃ v₄ : Lp W 4 μ,
      ((fun x : E4 => v₄ x) =ᵐ[μ] fun x => v₂ j x) ∧ ‖v₄‖ ≤ C * M := by
    apply four_limit_read (fun n => u₄ (s n) j) (v₂ j) (mul_nonneg hC.le hM)
      (fun n => (hu₄ (s n) j).2)
    filter_upwards [hPointwise, ae_all_iff.mpr fun n => (hu₄ (s n) j).1] with x hx hRep
    rw [show (fun n => u₄ (s n) j x) = (fun n => u (s n) j x) from funext hRep]
    exact hx j
  choose v₄ hRep₄ hNorm₄ using hFourLimit
  refine ⟨s, u₃, u₄, v₂, v₃, v₄, hr.comp ht, ?_, ?_, ?_, hPointwise⟩
  · exact fun n j => ⟨hu₃ n j, (hu₄ n j).1, (hu₄ n j).2⟩
  · exact fun j => ⟨(lower_ae hp₂ (v₃ j)).symm, hRep₄ j, hNorm₄ j⟩
  · exact fun j => ⟨(hV₂ j).comp ht.tendsto_atTop, (hV₃ j).comp ht.tendsto_atTop⟩

#print axioms the_same_h1_jets_have_their_actual_subcritical_strong_limit

end KnotHolonomy.ProofExecution20261113.OriginalH1JetsHaveTheirActualSubcriticalStrongLimit
