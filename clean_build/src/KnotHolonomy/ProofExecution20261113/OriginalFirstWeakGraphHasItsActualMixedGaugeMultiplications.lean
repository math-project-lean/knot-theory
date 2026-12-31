import KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallBilinearProductsPreserveTheirActualSecondGraph
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallWeakJetsKeepTheirActualLinearReads
import KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ProofExecution20261113.OriginalFirstWeakGraphHasItsActualMixedGaugeMultiplications

universe u v w
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 μ L3 Jet weak weakJet)
open OriginalUnitBallStrongWeakJetsHaveTheirActualBilinearRows (smoothCore)
open OriginalUnitBallWeakJetsKeepTheirActualLinearReads (mapL3)

abbrev FirstJet (U : Type u) [NormedAddCommGroup U] := L3 U × (Fin 4 → L3 U)

def firstRows {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] (a : FirstJet U) : Prop :=
  ∀ i, weak a.1 (a.2 i) i

def ExpectedActualFiniteCoefficientFirstGraphHasItsStrongCore : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (U : Type u) [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U],
    ∃ C : ℝ, 0 < C ∧ ∀ a : FirstJet U, firstRows a →
      ∃ (f : Lp U 12 μ) (F : ℕ → E4 → U),
        ((fun x : E4 => f x) =ᵐ[μ] fun x => a.1 x) ∧ ‖f‖ ≤ C * ‖a‖ ∧
        smoothCore a.1 a.2 F ∧
        Tendsto (fun n => eLpNorm (fun x => F n x - a.1 x) 12 μ) atTop (𝓝 0)

def ExpectedActualFirstWeakGraphKeepsItsLinearRead : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (U : Type u) [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (X : Submodule ℝ (FirstJet U)) (Y : Submodule ℝ (FirstJet V)),
    (X : Set (FirstJet U)) = {a | firstRows a} → (Y : Set (FirstJet V)) = {a | firstRows a} →
    ∀ A : U →L[ℝ] V, ∃ P : X →L[ℝ] Y, ∀ a : X,
      (P a).val.1 = mapL3 A a.val.1 ∧
      ∀ i, (P a).val.2 i = mapL3 A (a.val.2 i)

def ExpectedActualFirstJetCriticalContinuousRead : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (U : Type u) [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (X : Submodule ℝ (FirstJet U)), (X : Set (FirstJet U)) = {a | firstRows a} →
    ∃ (E : X →L[ℝ] Lp U 12 μ) (C : ℝ), 0 < C ∧ ‖E‖ ≤ C ∧
      ∀ a : X, (fun x : E4 => E a x) =ᵐ[μ] fun x => a.val.1 x

def ExpectedActualOrderedCoordinateReadsToSameFirstGraph : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (U : Type u) [NormedAddCommGroup U] [NormedSpace ℝ U]
    (X : Submodule ℝ (FirstJet U)) (Y : Submodule ℝ (Jet U)),
    (X : Set (FirstJet U)) = {a | firstRows a} → (Y : Set (Jet U)) = {a | weakJet a} →
    ∃ D : Fin 4 → Y →L[ℝ] X,
      ∀ (i : Fin 4) (u : Y), (D i u).val = (u.val.2.1 i, u.val.2.2 i)

def ExpectedActualMixedProductGivesContinuousFirstGraphMap : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (U : Type u) [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (W : Type w) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (X : Submodule ℝ (FirstJet U)) (Y : Submodule ℝ (Jet V)) (Z : Submodule ℝ (FirstJet W)),
    (X : Set (FirstJet U)) = {a | firstRows a} →
    (Y : Set (Jet V)) = {a | weakJet a} →
    (Z : Set (FirstJet W)) = {a | firstRows a} →
    ∃ C : ℝ, 0 < C ∧ ∀ m : U →L[ℝ] V →L[ℝ] W, ∃ T : X →L[ℝ] Y →L[ℝ] Z,
      (∀ a : X, ∀ b : Y, ‖T a b‖ ≤ C * ‖m‖ * ‖a‖ * ‖b‖) ∧
      ∀ a : X, ∀ b : Y,
        ((fun x : E4 => (T a b).val.1 x) =ᵐ[μ] fun x => m (a.val.1 x) (b.val.1 x)) ∧
        ∀ i, (fun x : E4 => (T a b).val.2 i x) =ᵐ[μ]
          fun x => m (a.val.2 i x) (b.val.1 x) + m (a.val.1 x) (b.val.2.1 i x)

def ExpectedActualUnitBallMatrixMixedLeftAndRightMultiplications : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (X : Submodule ℝ (FirstJet Matrix2)) (Y : Submodule ℝ (Jet Matrix2)),
    (X : Set (FirstJet Matrix2)) = {a | firstRows a} →
    (Y : Set (Jet Matrix2)) = {a | weakJet a} →
    ∃ (L : Y →L[ℝ] X →L[ℝ] X) (R : X →L[ℝ] Y →L[ℝ] X) (C : ℝ), 0 < C ∧
      (∀ a : X, ∀ b : Y, ‖L b a‖ ≤ C * ‖a‖ * ‖b‖ ∧ ‖R a b‖ ≤ C * ‖a‖ * ‖b‖) ∧
      ∀ a : X, ∀ b : Y,
        ((fun x : E4 => (L b a).val.1 x) =ᵐ[μ] fun x => b.val.1 x * a.val.1 x) ∧
        ((fun x : E4 => (R a b).val.1 x) =ᵐ[μ] fun x => a.val.1 x * b.val.1 x) ∧
        ∀ i,
          ((fun x : E4 => (L b a).val.2 i x) =ᵐ[μ]
            fun x => b.val.2.1 i x * a.val.1 x + b.val.1 x * a.val.2 i x) ∧
          ((fun x : E4 => (R a b).val.2 i x) =ᵐ[μ]
            fun x => a.val.2 i x * b.val.1 x + a.val.1 x * b.val.2.1 i x)

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (Ball TestDerivative)
open OriginalUnitBallStrongWeakJetsHaveTheirActualBilinearRows (D)
open OriginalUnitBallWeakJetsKeepTheirActualLinearReads
  (the_same_actual_first_weak_row_has_unique_derivative
    the_same_actual_linear_read_preserves_the_weak_rows)
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
  (the_actual_su2_matrix_algebra_has_its_real_continuous_maps
    the_actual_adjoint_matrix_read_has_its_skew_trace_projection)
open OriginalUnitBallBilinearProductsPreserveTheirActualSecondGraph
  (the_same_l12_and_second_graph_have_their_actual_l3_bilinear_product_jet)
open OriginalCompactAdjointSobolevCoulombProduct
  (original_unit_ball_weak_adjoint_first_jets_have_smooth_density_and_critical_bound)

open private smooth_directional_ibp directional_continuous from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallStrongWeakJetsHaveTheirActualBilinearRows
open private compact_test_bound test_mul_integrable test_derivative_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩

private instance : IsFiniteMeasure μ := by
  constructor
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact measure_ball_lt_top

private abbrev Adj := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel

private theorem memLp_of_continuous {U : Type*} [NormedAddCommGroup U]
    {F : E4 → U} (hF : Continuous F) (p : ℝ≥0∞) : MemLp F p μ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E4) 1).exists_bound_of_continuousOn hF.continuousOn
  refine (memLp_top_of_bound hF.aestronglyMeasurable C ?_).mono_exponent le_top
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  exact hC x (Metric.ball_subset_closedBall hx)

private theorem tendsto_toLp {U : Type*} [NormedAddCommGroup U]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : ℕ → E4 → U} {f : Lp U p μ}
    (hF : ∀ n, MemLp (F n) p μ)
    (h : Tendsto (fun n => eLpNorm (fun x => F n x - f x) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 f) := by
  have hco : (Lp.memLp f).toLp (fun x => f x) = f :=
    Lp.ext ((Lp.memLp f).coeFn_toLp)
  rw [← hco]
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF (fun x => f x) (Lp.memLp f)).2 h

private theorem tendsto_readLp {U : Type*} [NormedAddCommGroup U]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ℕ → Lp U p μ} {b : Lp U p μ}
    {F : ℕ → E4 → U} {f : E4 → U}
    (hA : ∀ n, (fun x : E4 => a n x) =ᵐ[μ] F n)
    (hB : (fun x : E4 => b x) =ᵐ[μ] f) (h : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun n => eLpNorm (fun x => F n x - f x) p μ) atTop (𝓝 0) := by
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' a b).1 h).congr fun n => ?_
  exact eLpNorm_congr_ae ((hA n).sub hB)

private theorem test_read {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : L3 U} {F : E4 → U} (hf : (fun x : E4 => f x) =ᵐ[μ] F) (φ : E4 → ℝ) :
    (∫ x : E4, φ x • f x ∂μ) = ∫ x : E4, φ x • F x ∂μ := by
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  exact congrArg (fun y : U => φ x • y) hx

private theorem test_sub {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [CompleteSpace U] (a b : L3 U) (φ : E4 → ℝ) (hφ : Continuous φ)
    (hK : HasCompactSupport φ) :
    (∫ x : E4, φ x • (a - b) x ∂μ) =
      (∫ x : E4, φ x • a x ∂μ) - (∫ x : E4, φ x • b x ∂μ) := by
  obtain ⟨M, _, hBound⟩ := compact_test_bound φ hφ hK
  have hAE : ∀ᵐ x ∂μ, |φ x| ≤ M := Eventually.of_forall hBound
  rw [test_read (Lp.coeFn_sub a b) φ, ← integral_sub
    (test_mul_integrable a hφ.aestronglyMeasurable hAE)
    (test_mul_integrable b hφ.aestronglyMeasurable hAE)]
  congr 1
  funext x
  exact smul_sub _ _ _

private theorem smooth_weak
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {F : E4 → U} (hF : ContDiff ℝ ∞ F) (i : Fin 4) {a d : L3 U}
    (ha : (fun x : E4 => a x) =ᵐ[μ] F) (hd : (fun x : E4 => d x) =ᵐ[μ] D F i) :
    weak a d i := by
  intro ψ hψ hK hB
  rw [test_read hd ψ, test_read ha (TestDerivative ψ i)]
  exact smooth_directional_ibp hF hψ hK hB i

private theorem weak_sub {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    {a b c d : L3 U} {i : Fin 4} (ha : weak a b i) (hc : weak c d i) :
    weak (a - c) (b - d) i := by
  intro ψ hψ hK hB
  rw [test_sub b d ψ hψ.continuous hK,
    test_sub a c (TestDerivative ψ i) (test_derivative_smooth hψ i).continuous (hK.fderiv_apply ℝ _),
    ha ψ hψ hK hB, hc ψ hψ hK hB]
  abel

private theorem actual_adjoint_core :
    ∃ C : ℝ, 0 < C ∧ ∀ a : FirstJet Adj, firstRows a →
      ∃ (f : Lp Adj 12 μ) (F : ℕ → E4 → Adj),
        ((fun x : E4 => f x) =ᵐ[μ] fun x => a.1 x) ∧
        ‖f‖ ≤ C * (‖a.1‖ + ∑ i, ‖a.2 i‖) ∧
        smoothCore a.1 a.2 F ∧
        Tendsto (fun n => eLpNorm (fun x => F n x - f x) 12 μ) atTop (𝓝 0) := by
  have hSob :
      ∃ C : ℝ, 0 < C ∧ ∀ a : FirstJet Adj, firstRows a →
        MemLp (fun x : E4 => a.1 x) 12 μ ∧
        (eLpNorm (fun x : E4 => a.1 x) 12 μ).toReal ≤ C * (‖a.1‖ + ∑ i, ‖a.2 i‖) ∧
        ∃ F : ℕ → E4 → Adj, smoothCore a.1 a.2 F := by
    have h3 : ENNReal.ofReal (3 : ℝ) = 3 := by norm_num
    have h12 : ENNReal.ofReal (4 * 3 / (4 - 3) : ℝ) = 12 := by norm_num
    have hTransport (p q : ℝ≥0∞) [Fact (1 ≤ p)]
        (hp : p = ENNReal.ofReal (3 : ℝ))
        (hq : q = ENNReal.ofReal (4 * 3 / (4 - 3) : ℝ)) :
        ∃ C : ℝ, 0 < C ∧ ∀ (u : Lp Adj p μ) (g : Fin 4 → Lp Adj p μ),
          (∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ball →
            ∀ i : Fin 4, (∫ x : E4, ψ x • g i x ∂μ) =
              -(∫ x : E4, D ψ i x • u x ∂μ)) →
          MemLp (fun x : E4 => u x) q μ ∧
          (eLpNorm (fun x : E4 => u x) q μ).toReal ≤ C * (‖u‖ + ∑ i, ‖g i‖) ∧
          ∃ F : ℕ → E4 → Adj,
            (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n)) ∧
            Tendsto (fun n => eLpNorm (fun x => F n x - u x) p μ) atTop (𝓝 0) ∧
            ∀ i, Tendsto (fun n => eLpNorm (fun x => D (F n) i x - g i x) p μ) atTop (𝓝 0) := by
      subst p
      subst q
      exact original_unit_ball_weak_adjoint_first_jets_have_smooth_density_and_critical_bound
        3 (by norm_num) (by norm_num)
    obtain ⟨C, hC, hCore⟩ := hTransport 3 12 h3.symm h12.symm
    refine ⟨C, hC, fun a ha => ?_⟩
    obtain ⟨hM, hB, F, hF, h₀, h₁⟩ :=
      hCore a.1 a.2 (fun ψ hψ hK hBall i => ha i ψ hψ hK hBall)
    exact ⟨hM, hB, F, fun n => (hF n).1, h₀, h₁⟩
  obtain ⟨C, hC, hCore⟩ := hSob
  refine ⟨C, hC, ?_⟩
  intro a ha
  obtain ⟨hMem, hBound, F, hF⟩ := hCore a ha
  let f := hMem.toLp (fun x : E4 => a.1 x)
  let F₃ (n : ℕ) := (memLp_of_continuous (hF.1 n).continuous 3).toLp (F n)
  let F₁₂ (n : ℕ) := (memLp_of_continuous (hF.1 n).continuous 12).toLp (F n)
  let G₃ (n : ℕ) (i : Fin 4) :=
    (memLp_of_continuous (directional_continuous (hF.1 n) i) 3).toLp (D (F n) i)
  have hF₃ (n : ℕ) : (fun x : E4 => F₃ n x) =ᵐ[μ] F n := MemLp.coeFn_toLp _
  have hF₁₂ (n : ℕ) : (fun x : E4 => F₁₂ n x) =ᵐ[μ] F n := MemLp.coeFn_toLp _
  have hG₃ (n : ℕ) (i : Fin 4) : (fun x : E4 => G₃ n i x) =ᵐ[μ] D (F n) i :=
    MemLp.coeFn_toLp _
  have hF₃lim : Tendsto F₃ atTop (𝓝 a.1) := tendsto_toLp _ hF.2.1
  have hG₃lim (i : Fin 4) : Tendsto (fun n => G₃ n i) atTop (𝓝 (a.2 i)) :=
    tendsto_toLp _ (hF.2.2 i)
  have hDiff (n : ℕ) : firstRows (F₃ n - a.1, fun i => G₃ n i - a.2 i) :=
    fun i => weak_sub (smooth_weak (hF.1 n) i (hF₃ n) (hG₃ n i)) (ha i)
  have hSize (n : ℕ) : ‖F₁₂ n - f‖ ≤ C * (‖F₃ n - a.1‖ + ∑ i, ‖G₃ n i - a.2 i‖) := by
    have hRead : (fun x : E4 => (F₁₂ n - f) x) =ᵐ[μ] fun x => (F₃ n - a.1) x :=
      ((Lp.coeFn_sub _ _).trans ((hF₁₂ n).sub hMem.coeFn_toLp)).trans
        (((Lp.coeFn_sub _ _).trans ((hF₃ n).sub EventuallyEq.rfl)).symm)
    rw [Lp.norm_def, eLpNorm_congr_ae hRead]
    exact (hCore _ (hDiff n)).2.1
  have hR : Tendsto (fun n => C * (‖F₃ n - a.1‖ + ∑ i, ‖G₃ n i - a.2 i‖)) atTop (𝓝 0) := by
    have h₀ := tendsto_iff_norm_sub_tendsto_zero.1 hF₃lim
    have h₁ := tendsto_finsetSum Finset.univ
      (fun i _ => tendsto_iff_norm_sub_tendsto_zero.1 (hG₃lim i))
    simpa using (h₀.add h₁).const_mul C
  have hF₁₂lim : Tendsto F₁₂ atTop (𝓝 f) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun n => norm_nonneg (F₁₂ n - f)) hSize hR)
  exact ⟨f, F, hMem.coeFn_toLp, (Lp.norm_toLp _ _).trans_le hBound, hF,
    tendsto_readLp hF₁₂ EventuallyEq.rfl hF₁₂lim⟩


private theorem adjoint_scalar_coordinate : ∃ (a : Adj) (s : Adj →L[ℝ] ℝ), s a = 1 := by
  obtain ⟨read, project, _, _, _, hRange⟩ :=
    the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  let M : Matrix2 := !![Complex.I, 0; 0, -Complex.I]
  have hM : M ∈ Set.range read := by
    rw [hRange]
    change star M = -M ∧ Matrix.trace M = 0
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [M]
    · simp [M, Matrix.trace, Fin.sum_univ_two]
  obtain ⟨a, ha⟩ := hM
  let entry : Matrix2 →ₗ[ℝ] ℂ :=
    { toFun := fun T => T 0 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let s : Adj →L[ℝ] ℝ := Complex.imCLM.comp (entry.toContinuousLinearMap.comp read)
  refine ⟨a, s, ?_⟩
  change (read a 0 0).im = 1
  rw [ha]
  simp [M]

private theorem sumLp_map_read {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (B : ι → Adj →L[ℝ] U) (a : ι → Lp Adj p μ) (F : ι → E4 → Adj)
    (ha : ∀ i, (fun x : E4 => a i x) =ᵐ[μ] F i) :
    (fun x : E4 => (∑ i, (B i).compLpL p μ (a i)) x) =ᵐ[μ] fun x => ∑ i, B i (F i x) := by
  have hSum := Lp.coeFn_finsetSum Finset.univ (fun i => (B i).compLpL p μ (a i))
  have hC : ∀ᵐ x ∂μ, ∀ i, (B i).compLpL p μ (a i) x = B i (F i x) :=
    Filter.eventually_all.2 fun i => ((B i).coeFn_compLpL (a i)).trans
      ((ha i).mono fun _ hx => congrArg (B i) hx)
  filter_upwards [hSum, hC] with x hx hcx
  simpa only [Finset.sum_apply, hcx] using hx

private theorem reconstruct_tendsto {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (B : ι → Adj →L[ℝ] U) (G : ι → ℕ → E4 → Adj) (g : ι → Lp Adj p μ)
    (hM : ∀ i n, MemLp (G i n) p μ)
    (hG : ∀ i, Tendsto (fun n => eLpNorm (fun x => G i n x - g i x) p μ) atTop (𝓝 0))
    {u : E4 → U}
    (hu : (fun x : E4 => ∑ i, B i (g i x)) =ᵐ[μ] u) :
    Tendsto (fun n => eLpNorm (fun x => (∑ i, B i (G i n x)) - u x) p μ) atTop (𝓝 0) := by
  let Gp (i : ι) (n : ℕ) := (hM i n).toLp (G i n)
  have hLp : Tendsto (fun n => ∑ i, (B i).compLpL p μ (Gp i n)) atTop
      (𝓝 (∑ i, (B i).compLpL p μ (g i))) :=
    tendsto_finsetSum _ fun i _ =>
      ((B i).compLpL p μ).continuous.tendsto (g i) |>.comp (tendsto_toLp (hM i) (hG i))
  exact tendsto_readLp
    (fun n => sumLp_map_read B (fun i => Gp i n) (fun i => G i n)
      (fun i => (hM i n).coeFn_toLp))
    ((sumLp_map_read B g (fun i x => g i x) (fun _ => EventuallyEq.rfl)).trans hu) hLp

private theorem norm_mapL3_le {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (A : U →L[ℝ] V) (a : L3 U) :
    ‖mapL3 A a‖ ≤ ‖A‖ * ‖a‖ :=
  ((mapL3 A).le_opNorm a).trans
    (mul_le_mul_of_nonneg_right (A.norm_compLpL_le (p := 3) (μ := μ)) (norm_nonneg a))

private theorem first_row_norm_le {U : Type*} [NormedAddCommGroup U] (a : FirstJet U) (i : Fin 4) :
    ‖a.2 i‖ ≤ ‖a‖ :=
  (norm_le_pi_norm a.2 i).trans (norm_snd_le a)

private theorem first_size_le {U : Type*} [NormedAddCommGroup U] (a : FirstJet U) :
    ‖a.1‖ + ∑ i, ‖a.2 i‖ ≤ 5 * ‖a‖ := by
  calc
    _ ≤ ‖a‖ + ∑ _ : Fin 4, ‖a‖ :=
      add_le_add (norm_fst_le a) (Finset.sum_le_sum fun i _ => first_row_norm_le a i)
    _ = _ := by simp [Finset.sum_const]; ring

theorem the_same_finite_coefficient_first_graph_has_its_actual_strong_core :
    ExpectedActualFiniteCoefficientFirstGraphHasItsStrongCore.{u} := by
  intro U _ _ _
  let _ : CompleteSpace U := FiniteDimensional.complete ℝ U
  let ι := Fin (Module.finrank ℝ U)
  let e : Module.Basis ι ℝ U := Module.finBasis ℝ U
  obtain ⟨v, s, hs⟩ := adjoint_scalar_coordinate
  let A (k : ι) : U →L[ℝ] Adj := (e.coord k).toContinuousLinearMap.smulRight v
  let B (k : ι) : Adj →L[ℝ] U := s.smulRight (e k)
  have hReco (x : U) : ∑ k, B k (A k x) = x := by
    simp [A, B, hs, Module.Basis.coord_apply]
  obtain ⟨K, hK, hCore⟩ := actual_adjoint_core
  let C := 1 + ∑ k, ‖B k‖ * (K * (‖A k‖ * 5))
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro a ha
  let q (k : ι) : FirstJet Adj := (mapL3 (A k) a.1, fun i => mapL3 (A k) (a.2 i))
  have hA k := the_same_actual_linear_read_preserves_the_weak_rows U Adj (A k)
  have hq (k : ι) : firstRows (q k) := fun i => (hA k).2.1 _ _ i (ha i)
  choose f G hf hBound hG hLim₁₂ using fun k => hCore (q k) (hq k)
  let F (n : ℕ) (x : E4) : U := ∑ k, B k (G k n x)
  let r : Lp U 12 μ := ∑ k, (B k).compLpL 12 μ (f k)
  have hValue (f₀ : L3 U) (p : ℝ≥0∞) {g : ι → Lp Adj p μ}
      (hg : ∀ k, (fun x : E4 => g k x) =ᵐ[μ] fun x => mapL3 (A k) f₀ x) :
      (fun x : E4 => ∑ k, B k (g k x)) =ᵐ[μ] fun x => f₀ x := by
    have hAll : ∀ᵐ x ∂μ, ∀ k, g k x = A k (f₀ x) :=
      Filter.eventually_all.2 fun k => (hg k).trans ((hA k).1 f₀)
    filter_upwards [hAll] with x hx
    simpa only [hx] using hReco (f₀ x)
  have hr : (fun x : E4 => r x) =ᵐ[μ] fun x => a.1 x :=
    (sumLp_map_read B f (fun k x => f k x) (fun _ => EventuallyEq.rfl)).trans (hValue a.1 12 hf)
  have hCSize (k : ι) :
      ‖(B k).compLpL 12 μ (f k)‖ ≤ (‖B k‖ * (K * (‖A k‖ * 5))) * ‖a‖ := by
    have hRows : ‖(q k).1‖ + ∑ i, ‖(q k).2 i‖ ≤ (‖A k‖ * 5) * ‖a‖ := by
      calc
        _ ≤ ‖A k‖ * ‖a.1‖ + ∑ i, ‖A k‖ * ‖a.2 i‖ :=
          add_le_add (norm_mapL3_le _ _) (Finset.sum_le_sum fun _ _ => norm_mapL3_le _ _)
        _ = ‖A k‖ * (‖a.1‖ + ∑ i, ‖a.2 i‖) := by rw [mul_add, Finset.mul_sum]
        _ ≤ ‖A k‖ * (5 * ‖a‖) := mul_le_mul_of_nonneg_left (first_size_le a) (norm_nonneg (A k))
        _ = _ := by ring
    calc
      _ ≤ ‖B k‖ * ‖f k‖ :=
        (((B k).compLpL 12 μ).le_opNorm (f k)).trans
          (mul_le_mul_of_nonneg_right ((B k).norm_compLpL_le (p := 12) (μ := μ)) (norm_nonneg (f k)))
      _ ≤ ‖B k‖ * (K * ((‖A k‖ * 5) * ‖a‖)) :=
        mul_le_mul_of_nonneg_left
          ((hBound k).trans (mul_le_mul_of_nonneg_left hRows hK.le)) (norm_nonneg (B k))
      _ = _ := by ring
  have hrBound : ‖r‖ ≤ C * ‖a‖ := by
    calc
      _ ≤ ∑ k, ‖(B k).compLpL 12 μ (f k)‖ := norm_sum_le _ _
      _ ≤ ∑ k, (‖B k‖ * (K * (‖A k‖ * 5))) * ‖a‖ := Finset.sum_le_sum fun k _ => hCSize k
      _ = (∑ k, ‖B k‖ * (K * (‖A k‖ * 5))) * ‖a‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg a)
  have hF (n : ℕ) : ContDiff ℝ ∞ (F n) :=
    ContDiff.sum fun k _ => (B k).contDiff.comp ((hG k).1 n)
  have hD (n : ℕ) (i : Fin 4) (x : E4) :
      D (F n) i x = ∑ k, B k (D (G k n) i x) := by
    have hd (k : ι) : DifferentiableAt ℝ (fun y => B k (G k n y)) x :=
      ((B k).contDiff.comp ((hG k).1 n)).differentiable (by simp) x
    have he (k : ι) : fderiv ℝ (fun y => B k (G k n y)) x =
        (B k).comp (fderiv ℝ (G k n) x) :=
      ((B k).hasFDerivAt.comp x (((hG k).1 n).differentiable (by simp) x).hasFDerivAt).fderiv
    simp only [D, F, fderiv_fun_sum (fun k _ => hd k), _root_.sum_apply,
      he, ContinuousLinearMap.comp_apply]
  refine ⟨r, F, hr, hrBound, ⟨hF, ?_, ?_⟩, ?_⟩
  · exact reconstruct_tendsto B G (fun k => (q k).1)
      (fun k n => memLp_of_continuous ((hG k).1 n).continuous 3)
      (fun k => (hG k).2.1) (hValue a.1 3 (fun _ => EventuallyEq.rfl))
  · intro i
    refine (reconstruct_tendsto B (fun k n => D (G k n) i) (fun k => (q k).2 i)
      (fun k n => memLp_of_continuous (directional_continuous ((hG k).1 n) i) 3)
      (fun k => (hG k).2.2 i) (hValue (a.2 i) 3 (fun _ => EventuallyEq.rfl))).congr fun n => ?_
    congr 1
    funext x
    rw [hD]
  · exact reconstruct_tendsto B G f
      (fun k n => memLp_of_continuous ((hG k).1 n).continuous 12) hLim₁₂ (hValue a.1 12 hf)


private theorem firstRows_of_member {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {X : Submodule ℝ (FirstJet U)} (hX : (X : Set (FirstJet U)) = {a | firstRows a}) (a : X) :
    firstRows a.val := by
  have h : a.val ∈ (X : Set (FirstJet U)) := a.property
  rwa [hX] at h

private theorem weakJet_of_member {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Y : Submodule ℝ (Jet V)} (hY : (Y : Set (Jet V)) = {a | weakJet a}) (b : Y) :
    weakJet b.val := by
  have h : b.val ∈ (Y : Set (Jet V)) := b.property
  rwa [hY] at h

theorem the_same_first_graph_preserves_its_actual_linear_reads :
    ExpectedActualFirstWeakGraphKeepsItsLinearRead.{u,v} := by
  intro U _ _ _ V _ _ _ X Y hX hY A
  let f : FirstJet U →L[ℝ] L3 U := ContinuousLinearMap.fst ℝ _ _
  let g : FirstJet U →L[ℝ] (Fin 4 → L3 U) := ContinuousLinearMap.snd ℝ _ _
  let r (i : Fin 4) : FirstJet U →L[ℝ] L3 U := (ContinuousLinearMap.proj i).comp g
  let Q : FirstJet U →L[ℝ] FirstJet V :=
    ((mapL3 A).comp f).prod (ContinuousLinearMap.pi fun i => (mapL3 A).comp (r i))
  have hQ (a : X) : Q a.val ∈ Y := by
    change Q a.val ∈ (Y : Set (FirstJet V))
    rw [hY]
    have h := (the_same_actual_linear_read_preserves_the_weak_rows U V A).2.1
    exact fun i => h _ _ i (firstRows_of_member hX a i)
  exact ⟨(Q.comp X.subtypeL).codRestrict Y hQ, fun _ => ⟨rfl, fun _ => rfl⟩⟩

theorem the_same_first_graph_has_its_actual_critical_continuous_read :
    ExpectedActualFirstJetCriticalContinuousRead.{u} := by
  intro U _ _ _ X hX
  obtain ⟨C, hC, hCore⟩ := the_same_finite_coefficient_first_graph_has_its_actual_strong_core U
  have hRep (a : X) :
      ∃ f : Lp U 12 μ, ((fun x : E4 => f x) =ᵐ[μ] fun x => a.val.1 x) ∧ ‖f‖ ≤ C * ‖a‖ := by
    obtain ⟨f, _, hf, hBound, _, _⟩ := hCore a.val (firstRows_of_member hX a)
    exact ⟨f, hf, hBound⟩
  choose f hf hBound using hRep
  let E₀ : X →ₗ[ℝ] Lp U 12 μ :=
    { toFun := f
      map_add' := by
        intro a b
        apply Lp.ext
        exact (hf (a + b)).trans ((Lp.coeFn_add a.val.1 b.val.1).trans
          (((Lp.coeFn_add (f a) (f b)).trans ((hf a).add (hf b))).symm))
      map_smul' := by
        intro r a
        apply Lp.ext
        refine (hf (r • a)).trans ((Lp.coeFn_smul r a.val.1).trans ?_)
        exact (((Lp.coeFn_smul r (f a)).trans ((hf a).mono fun _ hx =>
          congrArg (fun t : U => r • t) hx))).symm }
  let E := E₀.mkContinuous C hBound
  exact ⟨E, C, hC, ContinuousLinearMap.opNorm_le_bound _ hC.le hBound, hf⟩

theorem the_same_ordered_coordinates_enter_the_actual_first_graph :
    ExpectedActualOrderedCoordinateReadsToSameFirstGraph.{u} := by
  intro U _ _ X Y hX hY
  let tail : Jet U →L[ℝ] ((Fin 4 → L3 U) × (Fin 4 → Fin 4 → L3 U)) :=
    ContinuousLinearMap.snd ℝ _ _
  let rows := (ContinuousLinearMap.fst ℝ _ _).comp tail
  let drows := (ContinuousLinearMap.snd ℝ _ _).comp tail
  let Q (i : Fin 4) : Jet U →L[ℝ] FirstJet U :=
    ((ContinuousLinearMap.proj i).comp rows).prod ((ContinuousLinearMap.proj i).comp drows)
  have hQ (i : Fin 4) (b : Y) : Q i b.val ∈ X := by
    change Q i b.val ∈ (X : Set (FirstJet U))
    rw [hX]
    exact (weakJet_of_member hY b).2 i
  exact ⟨fun i => ((Q i).comp Y.subtypeL).codRestrict X (hQ i), fun _ _ => rfl⟩

private theorem first_graph_value_unique {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {Z : Submodule ℝ (FirstJet W)}
    (hZ : (Z : Set (FirstJet W)) = {a | firstRows a})
    (a b : Z) (h₀ : a.val.1 = b.val.1) : a = b := by
  apply Subtype.ext
  refine Prod.ext h₀ (funext fun i => ?_)
  have ha := firstRows_of_member hZ a i
  rw [h₀] at ha
  exact the_same_actual_first_weak_row_has_unique_derivative W _ _ _ i ha
    (firstRows_of_member hZ b i)

private theorem read_smul {p : ℝ≥0∞} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (r : ℝ) {a : Lp W p μ} {f : E4 → W}
    (ha : (fun x : E4 => a x) =ᵐ[μ] f) :
    (fun x : E4 => (r • a) x) =ᵐ[μ] fun x => r • f x :=
  (Lp.coeFn_smul r a).trans (ha.mono fun _ hx => congrArg (fun w : W => r • w) hx)

private theorem read_add {W : Type*} [NormedAddCommGroup W] {a b : L3 W} {f g : E4 → W}
    (ha : (fun x : E4 => a x) =ᵐ[μ] f) (hb : (fun x : E4 => b x) =ᵐ[μ] g) :
    (fun x : E4 => (a + b) x) =ᵐ[μ] fun x => f x + g x :=
  (Lp.coeFn_add a b).trans (ha.add hb)

private theorem mixed_bilinear_of_reads
    {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {X : Submodule ℝ (FirstJet U)} {Y : Submodule ℝ (Jet V)} {Z : Submodule ℝ (FirstJet W)}
    (hZ : (Z : Set (FirstJet W)) = {a | firstRows a})
    (m : U →L[ℝ] V →L[ℝ] W) (r : X → Y → Z)
    (hRead : ∀ a : X, ∀ b : Y, (fun t : E4 => (r a b).val.1 t) =ᵐ[μ]
      fun t => m (a.val.1 t) (b.val.1 t))
    (K : ℝ) (hBound : ∀ a : X, ∀ b : Y, ‖r a b‖ ≤ K * ‖a‖ * ‖b‖) :
    ∃ T : X →L[ℝ] Y →L[ℝ] Z, ∀ a b, T a b = r a b := by
  let L : X →ₗ[ℝ] Y →ₗ[ℝ] Z := LinearMap.mk₂' ℝ ℝ r
    (by
      intro a₁ a₂ b
      apply first_graph_value_unique hZ
      apply Lp.ext
      have ha : (fun t : E4 => (a₁ + a₂).val.1 t) =ᵐ[μ] fun t => a₁.val.1 t + a₂.val.1 t :=
        Lp.coeFn_add a₁.val.1 a₂.val.1
      refine (hRead (a₁ + a₂) b).trans (?_ : _ =ᵐ[μ] _)
      refine EventuallyEq.trans ?_ (read_add (hRead a₁ b) (hRead a₂ b)).symm
      filter_upwards [ha] with t ht
      simp only [ht, map_add, _root_.add_apply])
    (by
      intro c a b
      apply first_graph_value_unique hZ
      apply Lp.ext
      have ha : (fun t : E4 => (c • a).val.1 t) =ᵐ[μ] fun t => c • a.val.1 t :=
        Lp.coeFn_smul c a.val.1
      refine (hRead (c • a) b).trans (EventuallyEq.trans ?_ (read_smul c (hRead a b)).symm)
      filter_upwards [ha] with t ht
      simp only [ht, map_smul, _root_.smul_apply])
    (by
      intro a b₁ b₂
      apply first_graph_value_unique hZ
      apply Lp.ext
      have hb : (fun t : E4 => (b₁ + b₂).val.1 t) =ᵐ[μ] fun t => b₁.val.1 t + b₂.val.1 t :=
        Lp.coeFn_add b₁.val.1 b₂.val.1
      refine (hRead a (b₁ + b₂)).trans (EventuallyEq.trans ?_
        (read_add (hRead a b₁) (hRead a b₂)).symm)
      filter_upwards [hb] with t ht
      simp only [ht, map_add])
    (by
      intro c a b
      apply first_graph_value_unique hZ
      apply Lp.ext
      have hb : (fun t : E4 => (c • b).val.1 t) =ᵐ[μ] fun t => c • b.val.1 t :=
        Lp.coeFn_smul c b.val.1
      refine (hRead a (c • b)).trans (EventuallyEq.trans ?_ (read_smul c (hRead a b)).symm)
      filter_upwards [hb] with t ht
      simp only [ht, map_smul])
  exact ⟨L.mkContinuous₂ K hBound, fun _ _ => rfl⟩

theorem the_same_mixed_product_has_its_actual_continuous_first_graph_map :
    ExpectedActualMixedProductGivesContinuousFirstGraphMap.{u,v,w} := by
  intro U _ _ _ V _ _ _ W _ _ _ X Y Z hX hY hZ
  obtain ⟨A, hA, hMixed⟩ := the_same_l12_and_second_graph_have_their_actual_l3_bilinear_product_jet U V W
  obtain ⟨K, hK, hCore⟩ := the_same_finite_coefficient_first_graph_has_its_actual_strong_core U
  let C := A * (5 + K)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro m
  have hResult (a : X) (b : Y) :
      ∃ r : Z, ‖r‖ ≤ C * ‖m‖ * ‖a‖ * ‖b‖ ∧
        ((fun t : E4 => r.val.1 t) =ᵐ[μ] fun t => m (a.val.1 t) (b.val.1 t)) ∧
        ∀ i, (fun t : E4 => r.val.2 i t) =ᵐ[μ]
          fun t => m (a.val.2 i t) (b.val.1 t) + m (a.val.1 t) (b.val.2.1 i t) := by
    obtain ⟨f, F, hf, hFBound, hF, _⟩ := hCore a.val (firstRows_of_member hX a)
    have hMem : MemLp (fun t : E4 => a.val.1 t) 12 μ := (Lp.memLp f).ae_eq hf
    have hCritical : (eLpNorm (fun t : E4 => a.val.1 t) 12 μ).toReal ≤ K * ‖a‖ := by
      rw [← eLpNorm_congr_ae hf, ← Lp.norm_def]
      exact hFBound
    obtain ⟨z, dz, hz, hd, hSize⟩ := hMixed m a.val.1 a.val.2 F b.val hF hMem
      (weakJet_of_member hY b)
    let r : FirstJet W := (z, dz)
    have hr : r ∈ Z := by
      change r ∈ (Z : Set (FirstJet W))
      rw [hZ]
      exact fun i => (hd i).2
    have hNorm : ‖r‖ ≤ ‖z‖ + ∑ i, ‖dz i‖ := by
      have hNonneg : 0 ≤ ∑ i, ‖dz i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      apply norm_prod_le_iff.2
      refine ⟨le_add_of_nonneg_right hNonneg, ?_⟩
      refine (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) hNonneg)).2 fun i => ?_
      exact (Finset.single_le_sum (fun k _ => norm_nonneg (dz k)) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (norm_nonneg _))
    refine ⟨⟨r, hr⟩, ?_, hz, fun i => (hd i).1⟩
    change ‖r‖ ≤ C * ‖m‖ * ‖a‖ * ‖b‖
    have hInput : ‖a.val.1‖ + (∑ i, ‖a.val.2 i‖) +
        (eLpNorm (fun t : E4 => a.val.1 t) 12 μ).toReal ≤ (5 + K) * ‖a‖ := by
      rw [add_mul]
      exact add_le_add (first_size_le a.val) hCritical
    calc
      ‖r‖ ≤ _ := hNorm.trans hSize
      _ ≤ A * ‖m‖ * ((5 + K) * ‖a‖) * ‖b‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInput (by positivity)) (norm_nonneg _)
      _ = _ := by dsimp only [C]; ring
  choose r hBound hRead hDeriv using hResult
  obtain ⟨T, hT⟩ := mixed_bilinear_of_reads hZ m r hRead (C * ‖m‖) hBound
  refine ⟨T, fun a b => hT a b ▸ hBound a b, ?_⟩
  intro a b
  rw [hT]
  exact ⟨hRead a b, hDeriv a b⟩

theorem the_same_matrix_graphs_have_their_actual_mixed_left_and_right_multiplications :
    ExpectedActualUnitBallMatrixMixedLeftAndRightMultiplications := by
  intro X Y hX hY
  obtain ⟨m, _, _, hm, _, _, _⟩ := the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  obtain ⟨K, hK, h⟩ := the_same_mixed_product_has_its_actual_continuous_first_graph_map
    Matrix2 Matrix2 Matrix2 X Y X hX hY hX
  obtain ⟨R, hNormR, hReadR⟩ := h m
  obtain ⟨L, hNormL, hReadL⟩ := h m.flip
  let C := K * (‖m‖ + 1)
  refine ⟨L.flip, R, C, by dsimp only [C]; positivity, ?_, ?_⟩
  · intro a b
    have hC : K * ‖m‖ ≤ C :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hK.le
    have hC' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (norm_nonneg a)) (norm_nonneg b)
    refine ⟨?_, (hNormR a b).trans hC'⟩
    have hLeft := hNormL a b
    rw [ContinuousLinearMap.opNorm_flip] at hLeft
    exact hLeft.trans hC'
  · intro a b
    refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩⟩
    · filter_upwards [(hReadL a b).1] with t ht
      change (L a b).val.1 t = _
      exact ht.trans (hm _ _)
    · filter_upwards [(hReadR a b).1] with t ht
      exact ht.trans (hm _ _)
    · filter_upwards [(hReadL a b).2 i] with t ht
      change (L a b).val.2 i t = _
      exact ht.trans ((congrArg₂ (· + ·) (hm _ _) (hm _ _)).trans (add_comm _ _))
    · filter_upwards [(hReadR a b).2 i] with t ht
      exact ht.trans (congrArg₂ (· + ·) (hm _ _) (hm _ _))


end KnotHolonomy.ProofExecution20261113.OriginalFirstWeakGraphHasItsActualMixedGaugeMultiplications
