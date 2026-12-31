import KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 220000

namespace KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 Ball μ weakJet)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead actualGaugeRows)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (ReverseGaugeRows direction)

abbrev PhysicalFirstJet := OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2
abbrev MatrixThirdJet := OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry.Jet Matrix2

abbrev GaugeSecondJet :=
  Lp Matrix2 2 μ × ((Fin 4 → Lp Matrix2 2 μ) × (Fin 4 → Fin 4 → Lp Matrix2 2 μ))

def weakMatrixSecond (U : GaugeSecondJet) : Prop :=
  (∀ i : Fin 4, ∀ (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ball →
    (∫ x : E4, φ x • U.2.1 i x ∂μ) = -(∫ x : E4, direction φ i x • U.1 x ∂μ)) ∧
  ∀ i j : Fin 4, ∀ (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ball →
    (∫ x : E4, φ x • U.2.2 i j x ∂μ) = -(∫ x : E4, direction φ j x • U.2.1 i x ∂μ)

def ExpectedActualH1GaugeDescendsToItsBoundedWeakSecondJet : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∃ C : ℝ, 0 < C ∧
    ∀ (A a : Fin 4 → PhysicalFirstJet) (A₄ a₄ : Fin 4 → Lp V 4 μ)
      (v : MatrixThirdJet) (u : E4 → SU2),
      weakJet v →
      ((fun x : E4 => v.1 x) =ᵐ[μ] fun x => (u x : Matrix2)) →
      (∀ i, (fun x : E4 => A₄ i x) =ᵐ[μ] fun x => (A i).1 x) →
      (∀ i, (fun x : E4 => a₄ i x) =ᵐ[μ] fun x => (a i).1 x) →
      (∀ᵐ x ∂μ, actualGaugeRows (u x) (fun i => (A i).1 x) (fun k i => (A i).2 k x)
        (fun i => v.2.1 i x) (fun k i => v.2.2 i k x)
        (fun i => (a i).1 x) (fun k i => (a i).2 k x)) →
      ∃ (G : GaugeSecondJet) (P : Fin 4 → Lp Matrix2 4 μ),
        weakMatrixSecond G ∧
        ((fun x : E4 => G.1 x) =ᵐ[μ] fun x => v.1 x) ∧
        ((fun x : E4 => G.1 x) =ᵐ[μ] fun x => (u x : Matrix2)) ∧
        (∀ i, ((fun x : E4 => G.2.1 i x) =ᵐ[μ] fun x => v.2.1 i x) ∧
          ((fun x : E4 => P i x) =ᵐ[μ] fun x => G.2.1 i x)) ∧
        (∀ i j, (fun x : E4 => G.2.2 i j x) =ᵐ[μ] fun x => v.2.2 i j x) ∧
        (∀ᵐ x ∂μ, ReverseGaugeRows (u x) (fun i => (A i).1 x) (fun k i => (A i).2 k x)
          (fun i => G.2.1 i x) (fun k i => G.2.2 i k x)
          (fun i => (a i).1 x) (fun k i => (a i).2 k x)) ∧
        ‖P‖ ≤ C * (‖A₄‖ + ‖a₄‖) ∧
        ‖G‖ ≤ C * (1 + (‖A₄‖ + ‖a₄‖) ^ 2 + ‖A‖ + ‖a‖)


open scoped NNReal
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
  (the_actual_su2_matrix_algebra_has_its_real_continuous_maps
    the_actual_adjoint_matrix_read_has_its_skew_trace_projection)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets
  (the_same_gauge_rows_recover_their_actual_derivatives)
open private boundedLp constantLp_bound volumeFactor unitary_matrix_bound readLp_norm
  productLp_norm productLp_read add_read sub_read norm_add_sub_sub_le power_factor_le from
  KnotHolonomy.ProofExecution20261113.OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets
open private finiteP3P2 finiteP3P2_read from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace

set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩

local instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  change (((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0) : ℝ≥0∞)⁻¹) = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
    ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)]
  norm_cast
  norm_num⟩

private instance : IsFiniteMeasure μ := by
  constructor
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact measure_ball_lt_top

private def descendMatrixJet (v : MatrixThirdJet) : GaugeSecondJet :=
  ⟨finiteP3P2 μ v.1, (fun i => finiteP3P2 μ (v.2.1 i)),
    fun i j => finiteP3P2 μ (v.2.2 i j)⟩

private theorem same_weak_matrix_tests (v : MatrixThirdJet) (hv : weakJet v) :
    weakMatrixSecond (descendMatrixJet v) := by
  constructor
  · intro i φ hs hc ht
    have hValue := finiteP3P2_read μ v.1
    have hFirst := finiteP3P2_read μ (v.2.1 i)
    calc
      _ = ∫ x : E4, φ x • v.2.1 i x ∂μ :=
        integral_congr_ae (hFirst.mono fun x hx => congrArg (fun B : Matrix2 => φ x • B) hx)
      _ = -(∫ x : E4, direction φ i x • v.1 x ∂μ) := hv.1 i φ hs hc ht
      _ = _ := congrArg Neg.neg (integral_congr_ae
        (hValue.symm.mono fun x hx => congrArg (fun B : Matrix2 => direction φ i x • B) hx))
  · intro i j φ hs hc ht
    have hFirst := finiteP3P2_read μ (v.2.1 i)
    have hSecond := finiteP3P2_read μ (v.2.2 i j)
    calc
      _ = ∫ x : E4, φ x • v.2.2 i j x ∂μ :=
        integral_congr_ae (hSecond.mono fun x hx => congrArg (fun B : Matrix2 => φ x • B) hx)
      _ = -(∫ x : E4, direction φ j x • v.2.1 i x ∂μ) := hv.2 i j φ hs hc ht
      _ = _ := congrArg Neg.neg (integral_congr_ae
        (hFirst.symm.mono fun x hx => congrArg (fun B : Matrix2 => direction φ j x • B) hx))

private theorem same_matrix_read_in_lp (read : V →L[ℝ] Matrix2)
    (hr : ∀ a, read a = matrixRead a) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : Lp V p μ} {F : E4 → V} (h : (fun x : E4 => f x) =ᵐ[μ] F) :
    (fun x : E4 => read.compLpL p μ f x) =ᵐ[μ] fun x => matrixRead (F x) :=
  (read.coeFn_compLpL f).trans (h.mono fun _ hx => (congrArg read hx).trans (hr _))

private theorem first_matrix_row_in_lp
    (m : Matrix2 →L[ℝ] Matrix2 →L[ℝ] Matrix2) (hm : ∀ a b, m a b = a * b)
    (read : V →L[ℝ] Matrix2) (hr : ∀ a, read a = matrixRead a)
    (gTop : Lp Matrix2 ⊤ μ) (U : E4 → SU2)
    (hU : (fun x : E4 => gTop x) =ᵐ[μ] fun x => (U x : Matrix2))
    (B : ℝ) (hBm : ‖m‖ ≤ B) (hBr : ‖read‖ ≤ B) (hBg : ‖gTop‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f g : Lp V p μ) (F H : E4 → V)
    (hf : (fun x : E4 => f x) =ᵐ[μ] F) (hg : (fun x : E4 => g x) =ᵐ[μ] H) :
    ∃ P : Lp Matrix2 p μ,
      (fun x : E4 => P x) =ᵐ[μ]
        (fun x => (U x : Matrix2) * matrixRead (F x) - matrixRead (H x) * (U x : Matrix2)) ∧
      ‖P‖ ≤ B ^ 3 * (‖f‖ + ‖g‖) := by
  let fM := read.compLpL p μ f
  let gM := read.compLpL p μ g
  let P := m.holder p gTop fM - m.holder p gM gTop
  refine ⟨P, sub_read
    (productLp_read m hm hU (same_matrix_read_in_lp read hr hf))
    (productLp_read m hm (same_matrix_read_in_lp read hr hg) hU), ?_⟩
  calc
    ‖P‖ ≤ ‖m.holder p gTop fM‖ + ‖m.holder p gM gTop‖ := norm_sub_le _ _
    _ ≤ B * B * (B * ‖f‖) + B * (B * ‖g‖) * B :=
      add_le_add
        (productLp_norm m _ _ hBm hBg (readLp_norm read f hBr le_rfl))
        (productLp_norm m _ _ hBm (readLp_norm read g hBr le_rfl) hBg)
    _ = _ := by ring

private theorem reverse_gauge_rows_for_descended_jet
    (A a : Fin 4 → PhysicalFirstJet) (v : MatrixThirdJet) (u : E4 → SU2)
    (hRows : ∀ᵐ x ∂μ, actualGaugeRows (u x) (fun i => (A i).1 x) (fun k i => (A i).2 k x)
      (fun i => v.2.1 i x) (fun k i => v.2.2 i k x)
      (fun i => (a i).1 x) (fun k i => (a i).2 k x)) :
    ∀ᵐ x ∂μ, ReverseGaugeRows (u x) (fun i => (A i).1 x) (fun k i => (A i).2 k x)
      (fun i => (descendMatrixJet v).2.1 i x) (fun k i => (descendMatrixJet v).2.2 i k x)
      (fun i => (a i).1 x) (fun k i => (a i).2 k x) := by
  have hFirst : ∀ᵐ x ∂μ, ∀ i : Fin 4, (descendMatrixJet v).2.1 i x = v.2.1 i x :=
    ae_all_iff.mpr fun i => finiteP3P2_read μ (v.2.1 i)
  have hSecond : ∀ᵐ x ∂μ, ∀ i k : Fin 4, (descendMatrixJet v).2.2 i k x = v.2.2 i k x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => finiteP3P2_read μ (v.2.2 i k)
  filter_upwards [hRows, hFirst, hSecond] with x hx hfx hsx
  have hf : (fun i => (descendMatrixJet v).2.1 i x) = fun i => v.2.1 i x := funext hfx
  have hs : (fun k i => (descendMatrixJet v).2.2 i k x) = fun k i => v.2.2 i k x :=
    funext fun k => funext fun i => hsx i k
  rw [hf, hs]
  exact the_same_gauge_rows_recover_their_actual_derivatives _ _ _ _ _ _ _ hx

theorem the_same_h1_gauge_has_its_actual_bounded_weak_second_jet :
    ExpectedActualH1GaugeDescendsToItsBoundedWeakSecondJet := by
  obtain ⟨m, _, _, hm, _, _, _⟩ := the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  obtain ⟨read, _, hr, _, _, _⟩ := the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  let B : ℝ := 1 + ‖m‖ + ‖read‖ + volumeFactor ⊤ + volumeFactor 2
  have hbTop : 0 ≤ volumeFactor ⊤ := ENNReal.toReal_nonneg
  have hbTwo : 0 ≤ volumeFactor 2 := ENNReal.toReal_nonneg
  have hB : 1 ≤ B := by dsimp only [B]; linarith [norm_nonneg m, norm_nonneg read]
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hBm : ‖m‖ ≤ B := by dsimp only [B]; linarith [norm_nonneg read]
  have hBr : ‖read‖ ≤ B := by dsimp only [B]; linarith [norm_nonneg m]
  have hBTop : volumeFactor ⊤ ≤ B := by dsimp only [B]; linarith [norm_nonneg m, norm_nonneg read]
  have hBTwo : volumeFactor 2 ≤ B := by dsimp only [B]; linarith [norm_nonneg m, norm_nonneg read]
  let C : ℝ := 4 * B ^ 5
  have hC : 0 < C := by dsimp only [C]; positivity
  have hBC : B ^ 5 ≤ C := by dsimp only [C]; linarith [pow_nonneg hB₀ 5]
  refine ⟨C, hC, ?_⟩
  intro A a A₄ a₄ v u hWeak hu hA₄ ha₄ hRaw
  let G := descendMatrixJet v
  let S : ℝ := ‖A₄‖ + ‖a₄‖
  let T : ℝ := 1 + S ^ 2 + ‖A‖ + ‖a‖
  have hS : 0 ≤ S := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hT : 1 ≤ T := by dsimp only [T]; linarith [sq_nonneg S, norm_nonneg A, norm_nonneg a]
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have hAT : ‖A‖ ≤ T := by dsimp only [T]; linarith [sq_nonneg S, norm_nonneg a]
  have haT : ‖a‖ ≤ T := by dsimp only [T]; linarith [sq_nonneg S, norm_nonneg A]
  have hSumT : ‖A‖ + ‖a‖ ≤ T := by dsimp only [T]; linarith [sq_nonneg S]
  have hSAT : S * ‖A₄‖ ≤ T := by
    calc
      _ ≤ S * S := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hS
      _ ≤ T := by rw [← pow_two]; dsimp only [T]; linarith [norm_nonneg A, norm_nonneg a]
  have hSaT : S * ‖a₄‖ ≤ T := by
    calc
      _ ≤ S * S := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hS
      _ ≤ T := by rw [← pow_two]; dsimp only [T]; linarith [norm_nonneg A, norm_nonneg a]
  have hU₀ : (fun x : E4 => G.1 x) =ᵐ[μ] fun x => v.1 x := finiteP3P2_read μ v.1
  have hU : (fun x : E4 => G.1 x) =ᵐ[μ] fun x => (u x : Matrix2) := hU₀.trans hu
  have hMeas : AEStronglyMeasurable (fun x : E4 => (u x : Matrix2)) μ :=
    (Lp.aestronglyMeasurable v.1).congr hu
  obtain ⟨gTop, hGTop, hGTopNorm⟩ := boundedLp (p := ⊤) hMeas zero_le_one
    (.of_forall fun x => unitary_matrix_bound (u x))
  have hBg : ‖gTop‖ ≤ B := hGTopNorm.trans (by simpa only [mul_one] using hBTop)
  have hR := reverse_gauge_rows_for_descended_jet A a v u hRaw
  choose P hPFormula hPNorm using fun i : Fin 4 =>
    first_matrix_row_in_lp m hm read hr gTop u hGTop B hBm hBr hBg
      (A₄ i) (a₄ i) (fun x => (A i).1 x) (fun x => (a i).1 x) (hA₄ i) (ha₄ i)
  have hP (i : Fin 4) : (fun x : E4 => P i x) =ᵐ[μ] fun x => G.2.1 i x :=
    (hPFormula i).trans (hR.mono fun _ hx => (hx.1 i).symm)
  have hPBound (i : Fin 4) : ‖P i‖ ≤ B ^ 3 * S :=
    (hPNorm i).trans (mul_le_mul_of_nonneg_left
      (add_le_add (norm_le_pi_norm A₄ i) (norm_le_pi_norm a₄ i)) (pow_nonneg hB₀ 3))
  refine ⟨G, P, same_weak_matrix_tests v hWeak, hU₀, hU, ?_, ?_, hR, ?_, ?_⟩
  · intro i
    exact ⟨finiteP3P2_read μ (v.2.1 i), hP i⟩
  · intro i k
    exact finiteP3P2_read μ (v.2.2 i k)
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC.le hS)).2
    intro i
    calc
      ‖P i‖ ≤ B ^ 3 * S := hPBound i
      _ ≤ B ^ 5 * S := power_factor_le hB (k := 3) (n := 5) (by norm_num) hS le_rfl
      _ ≤ C * S := mul_le_mul_of_nonneg_right hBC hS
  have hZeroBound : ‖G.1‖ ≤ B := (constantLp_bound G.1 zero_le_one
    (hU.mono fun x hx => (le_of_eq (congrArg (fun Z : Matrix2 => ‖Z‖) hx)).trans
      (unitary_matrix_bound (u x)))).trans (by simpa only [mul_one] using hBTwo)
  have hFirstBound (i : Fin 4) : ‖G.2.1 i‖ ≤ B ^ 5 * T := by
    obtain ⟨P₂, hP₂, hP₂Norm⟩ :=
      first_matrix_row_in_lp m hm read hr gTop u hGTop B hBm hBr hBg
        (A i).1 (a i).1 (fun x => (A i).1 x) (fun x => (a i).1 x)
        Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
    have hFirstFormula : (fun x : E4 => G.2.1 i x) =ᵐ[μ]
        fun x => (u x : Matrix2) * matrixRead ((A i).1 x) - matrixRead ((a i).1 x) * (u x : Matrix2) :=
      hR.mono fun _ hx => hx.1 i
    have he : G.2.1 i = P₂ := Lp.ext (hFirstFormula.trans hP₂.symm)
    have hAn : ‖(A i).1‖ ≤ ‖A‖ := (norm_fst_le (A i)).trans (norm_le_pi_norm A i)
    have han : ‖(a i).1‖ ≤ ‖a‖ := (norm_fst_le (a i)).trans (norm_le_pi_norm a i)
    rw [he]
    exact hP₂Norm.trans (power_factor_le hB (k := 3) (n := 5) (by norm_num)
      (add_nonneg (norm_nonneg (A i).1) (norm_nonneg (a i).1)) ((add_le_add hAn han).trans hSumT))
  have hSecondBound (i k : Fin 4) : ‖G.2.2 i k‖ ≤ C * T := by
    let Au := read.compLpL 4 μ (A₄ i)
    let au := read.compLpL 4 μ (a₄ i)
    let AJ := read.compLpL 2 μ ((A i).2 k)
    let aJ := read.compLpL 2 μ ((a i).2 k)
    let p₁ := m.holder 2 (P k) Au
    let p₂ := m.holder 2 gTop AJ
    let p₃ := m.holder 2 aJ gTop
    let p₄ := m.holder 2 au (P k)
    have hAu := same_matrix_read_in_lp read hr (hA₄ i)
    have hau := same_matrix_read_in_lp read hr (ha₄ i)
    have hAJ := same_matrix_read_in_lp read hr (f := (A i).2 k) Filter.EventuallyEq.rfl
    have haJ := same_matrix_read_in_lp read hr (f := (a i).2 k) Filter.EventuallyEq.rfl
    have he : G.2.2 i k = p₁ + p₂ - p₃ - p₄ := by
      apply Lp.ext
      have hFormula := sub_read (sub_read (add_read
        (productLp_read m hm (r := 2) (hP k) hAu)
        (productLp_read m hm (r := 2) hGTop hAJ))
        (productLp_read m hm (r := 2) haJ hGTop))
        (productLp_read m hm (r := 2) hau (hP k))
      filter_upwards [hR, hFormula] with x hx hy
      exact (hx.2 k i).trans hy.symm
    have hAuN : ‖Au‖ ≤ B * ‖A₄‖ := readLp_norm read _ hBr (norm_le_pi_norm A₄ i)
    have hauN : ‖au‖ ≤ B * ‖a₄‖ := readLp_norm read _ hBr (norm_le_pi_norm a₄ i)
    have hAJN : ‖AJ‖ ≤ B * ‖A‖ := readLp_norm read _ hBr
      ((norm_le_pi_norm (A i).2 k).trans ((norm_snd_le (A i)).trans (norm_le_pi_norm A i)))
    have haJN : ‖aJ‖ ≤ B * ‖a‖ := readLp_norm read _ hBr
      ((norm_le_pi_norm (a i).2 k).trans ((norm_snd_le (a i)).trans (norm_le_pi_norm a i)))
    have h₁ : ‖p₁‖ ≤ B ^ 5 * T := calc
      _ ≤ B * (B ^ 3 * S) * (B * ‖A₄‖) := productLp_norm m _ _ hBm (hPBound k) hAuN
      _ = B ^ 5 * (S * ‖A₄‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSAT (pow_nonneg hB₀ 5)
    have h₂ : ‖p₂‖ ≤ B ^ 5 * T := calc
      _ ≤ B * B * (B * ‖A‖) := productLp_norm m _ _ hBm hBg hAJN
      _ = B ^ 3 * ‖A‖ := by ring
      _ ≤ _ := power_factor_le hB (k := 3) (n := 5) (by norm_num) (norm_nonneg _) hAT
    have h₃ : ‖p₃‖ ≤ B ^ 5 * T := calc
      _ ≤ B * (B * ‖a‖) * B := productLp_norm m _ _ hBm haJN hBg
      _ = B ^ 3 * ‖a‖ := by ring
      _ ≤ _ := power_factor_le hB (k := 3) (n := 5) (by norm_num) (norm_nonneg _) haT
    have h₄ : ‖p₄‖ ≤ B ^ 5 * T := calc
      _ ≤ B * (B * ‖a₄‖) * (B ^ 3 * S) := productLp_norm m _ _ hBm hauN (hPBound k)
      _ = B ^ 5 * (S * ‖a₄‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSaT (pow_nonneg hB₀ 5)
    rw [he]
    calc
      _ ≤ ‖p₁‖ + ‖p₂‖ + ‖p₃‖ + ‖p₄‖ := norm_add_sub_sub_le p₁ p₂ p₃ p₄
      _ ≤ B ^ 5 * T + B ^ 5 * T + B ^ 5 * T + B ^ 5 * T := add_le_add
        (add_le_add (add_le_add h₁ h₂) h₃) h₄
      _ = C * T := by dsimp only [C]; ring
  have hBase : B ≤ B ^ 5 * T := by
    simpa only [pow_one, mul_one] using
      (power_factor_le hB (k := 1) (n := 5) (by norm_num) zero_le_one hT)
  have hRaise : B ^ 5 * T ≤ C * T := mul_le_mul_of_nonneg_right hBC hT₀
  have hCT : 0 ≤ C * T := mul_nonneg hC.le hT₀
  change ‖G‖ ≤ C * T
  rw [Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff]
  exact ⟨hZeroBound.trans (hBase.trans hRaise),
    (pi_norm_le_iff_of_nonneg hCT).2 fun i => (hFirstBound i).trans hRaise,
    (pi_norm_le_iff_of_nonneg hCT).2 fun i => (pi_norm_le_iff_of_nonneg hCT).2 (hSecondBound i)⟩

#print axioms the_same_h1_gauge_has_its_actual_bounded_weak_second_jet

end KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet
