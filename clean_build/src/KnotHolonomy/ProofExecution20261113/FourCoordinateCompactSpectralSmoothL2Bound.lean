import KnotHolonomy.ProofExecution20261113.FourCoordinateQuantitativeSmoothFourierRepresentative
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Fourier.FourierTransform

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter
open scoped Topology MeasureTheory ContDiff ENNReal BigOperators InnerProductSpace BoundedContinuousFunction NNReal Pointwise FourierTransform

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateCompactSpectralSmoothL2Bound


private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B588:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_dd43afdaef72_B588_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B588" then
    IO.FS.withFile "B588_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Fiber := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev μ₀ : Measure E4 := volume

private abbrev compactFactor (K : Set E4) : ℝ := (μ₀ K).toReal ^ (1 / 2 : ℝ)

private theorem compact_l1_le_l2 {K : Set E4} (hK : IsCompact K) {u : E4 → Fiber}
    (huK : Function.support u ⊆ K) (hu : MemLp u 2 μ₀) :
    (∫ x : E4, ‖u x‖ ∂μ₀) ≤ compactFactor K * ‖hu.toLp u‖ := by
  have hRestrict (p : ℝ≥0∞) : eLpNorm u p μ₀ = eLpNorm u p (μ₀.restrict K) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet, Set.indicator_eq_self.2 huK]
  have hMeas : AEStronglyMeasurable u (μ₀.restrict K) :=
    hu.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hCompare := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := 1) (q := 2) (by norm_num) hMeas
  have hPower : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by
    norm_num
  rw [hPower, Measure.restrict_apply_univ, ← hRestrict 1, ← hRestrict 2] at hCompare
  have hMeasure : μ₀ K < (⊤ : ℝ≥0∞) := hK.measure_lt_top
  have hFinite : eLpNorm u 2 μ₀ * (μ₀ K) ^ (1 / 2 : ℝ) < (⊤ : ℝ≥0∞) :=
    ENNReal.mul_lt_top hu.eLpNorm_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hMeasure.ne)
  have huOne : MemLp u 1 μ₀ := memLp_iff.2 (hCompare.trans_lt hFinite)
  have huInt : Integrable u μ₀ := memLp_one_iff_integrable.1 huOne
  have hMass : (∫ x : E4, ‖u x‖ ∂μ₀) = (eLpNorm u 1 μ₀).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm huInt.aestronglyMeasurable,
      integral_norm_eq_lintegral_enorm huInt.aestronglyMeasurable]
  have hReal := ENNReal.toReal_mono hFinite.ne hCompare
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Lp.norm_toLp u hu] at hReal
  rw [hMass, mul_comm]
  exact hReal

run_cmd recordBoundary "SAME_COMPACT_HAAR_L1_L2_BOUND"

set_option linter.unusedTactic false in
theorem same_compact_inverse_fourier_representative_is_bounded_by_actual_l2_words :
let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
  let μ : Measure E4 := volume;
  let d := fun (u : E4 → C) (i : Fin 4) (x : E4) => fderiv ℝ u x (basis i);
  let WD := fun (i : Fin 4) (u v : E4 → C) =>
    ∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x : E4 => inner ℂ (φ x) (v x)) μ ∧
      Integrable (fun x : E4 => inner ℂ (d φ i x) (u x)) μ ∧
      (∫ x : E4, inner ℂ (φ x) (v x) ∂μ) = -(∫ x : E4, inner ℂ (d φ i x) (u x) ∂μ);
  let Word := List (Fin 4);
  let Field := E4 → C;
  ∀ (K : Set E4), IsCompact K →
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ (L : ℝ) (v : Field), 0 ≤ L →
        (∀ r : ℕ, ∃ W : Word → Field,
          W [] = v ∧
          (∀ w : Word, w.length ≤ r → MemLp (W w) 2 μ ∧ Function.support (W w) ⊆ K) ∧
          (∀ (w : Word) (i : Fin 4), w.length < r → WD i (W w) (W (i :: w)))) →
        (∃ W : Word → Field,
          W [] = v ∧
          (∀ w : Word, w.length ≤ 6 →
            ∃ hw : MemLp (W w) 2 μ, Function.support (W w) ⊆ K ∧ ‖hw.toLp (W w)‖ ≤ L) ∧
          (∀ (w : Word) (i : Fin 4), w.length < 6 → WD i (W w) (W (i :: w)))) →
        let f := 𝓕⁻ (𝓕 v);
        ContDiff ℝ ∞ f ∧ f =ᵐ[μ] v ∧ Function.support f ⊆ K ∧
        ∀ x : E4, ‖f x‖ ≤ C₀ * L := by

  intro C μ d WD Word Field K hK
  let A : ℝ := 8 * (∫ ξ : E4, ((1 + ‖ξ‖^2)^3)⁻¹ ∂μ)
  let a : ℝ := (Real.pi⁻¹)^6
  let S : ℝ := compactFactor K
  have hB582 :=
    FourCoordinateQuantitativeSmoothFourierRepresentative.original_compact_word_fourier_inverse_has_uniform_supremum_bound
  have hA : 0 ≤ A := hB582.2.1
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hS : 0 ≤ S := by dsimp only [S, compactFactor]; positivity
  let C₀ : ℝ := A * S * (1 + 4*a)
  have hC₀ : 0 ≤ C₀ := mul_nonneg (mul_nonneg hA hS) (by positivity)
  refine ⟨C₀, hC₀, ?_⟩
  intro L v hL hAll hSix f
  obtain ⟨W, hW, hBound, hWeak⟩ := hSix
  have hStart : ∃ hv : MemLp v 2 μ, Function.support v ⊆ K ∧ ‖hv.toLp v‖ ≤ L := by
    simpa only [hW] using hBound [] (by simp)
  obtain ⟨hv, hvK, hvL⟩ := hStart
  have hTable (w : Word) (hw : w.length ≤ 6) : MemLp (W w) 2 μ ∧ Function.support (W w) ⊆ K := by
    obtain ⟨hwMem, hwK, _⟩ := hBound w hw
    exact ⟨hwMem, hwK⟩
  obtain ⟨hSmooth, hAE, hSupport, hPoint⟩ := hB582.2.2 K v hK hvK hv hAll
  run_tac do
    liftM (recordBoundary "ACTUAL_B582_SAME_SMOOTH_INVERSE")
  refine ⟨hSmooth, hAE, hSupport, ?_⟩
  let mass : Field → ℝ := fun u => ∫ x : E4, ‖u x‖ ∂μ
  have hMassV : mass v ≤ S * L :=
    (compact_l1_le_l2 hK hvK hv).trans (mul_le_mul_of_nonneg_left hvL hS)
  have hMassW (i : Fin 4) : mass (W (List.replicate 6 i)) ≤ S * L := by
    obtain ⟨hwMem, hwK, hwL⟩ := hBound (List.replicate 6 i) (by simp)
    exact (compact_l1_le_l2 hK hwK hwMem).trans (mul_le_mul_of_nonneg_left hwL hS)
  have hSum : (∑ i : Fin 4, mass (W (List.replicate 6 i))) ≤ 4 * (S * L) := by
    calc
      _ ≤ ∑ _ : Fin 4, S * L := Finset.sum_le_sum fun i _ => hMassW i
      _ = _ := by simp [nsmul_eq_mul]
  intro x
  calc
    ‖f x‖ ≤ A * (mass v + a * ∑ i : Fin 4, mass (W (List.replicate 6 i))) :=
      hPoint W hW hTable hWeak x
    _ ≤ A * (S * L + a * (4 * (S * L))) :=
      mul_le_mul_of_nonneg_left (add_le_add hMassV (mul_le_mul_of_nonneg_left hSum ha)) hA
    _ = C₀ * L := by dsimp only [C₀]; ring

run_cmd recordBoundary "ACTUAL_SIX_WORD_POINTWISE_BOUND"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateCompactSpectralSmoothL2Bound
