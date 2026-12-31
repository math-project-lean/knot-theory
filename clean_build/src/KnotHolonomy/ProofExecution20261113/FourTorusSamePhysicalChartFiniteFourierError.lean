import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourTorusFourierTailFromActualDerivatives
import KnotHolonomy.ProofExecution20261113.FourTorusSamePhysicalWeakDerivativeFourierModes
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1100000
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.ambiguousOpen false

namespace KnotHolonomy.ProofExecution20261113.FourTorusSamePhysicalChartFiniteFourierError

open MeasureTheory Set Complex Function UnitAddTorus
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators ENNReal _root_.Topology InnerProductSpace ContDiff

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B490:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_51acc8e3979e_B490_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B490" then
    IO.FS.withFile "B490_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private theorem l2_norm_sq {X : Type} [MeasurableSpace X] (ν : Measure X)
    (G : Lp ℂ 2 ν) : (∫ z : X, ‖G z‖ ^ 2 ∂ν) = ‖G‖ ^ 2 := by
  calc
    _ = ∫ z : X, RCLike.re (inner ℂ (G z) (G z)) ∂ν := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z =>
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (G z)
    _ = RCLike.re (∫ z : X, inner ℂ (G z) (G z) ∂ν) :=
      integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) G G)
    _ = _ := by
      rw [← MeasureTheory.L2.inner_def]
      exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) G).symm

private theorem physical_derivative_norm_sq {X : Type} [MeasurableSpace X]
    (ν : Measure X) (μ : Measure E4) (C : Set E4) (xMap : X → E4)
    (c : ℝ) (hc : 0 ≤ c) (hEmbed : MeasurableEmbedding xMap)
    (hMeasure : MeasurePreserving xMap ν (ENNReal.ofReal c • μ.restrict C))
    (G : Lp ℂ 2 ν) (g : E4 → ℂ) (hAE : (fun z : X => G z) =ᵐ[ν] g ∘ xMap)
    (hSupp : Function.support g ⊆ C) :
    ‖G‖ ^ 2 = c * (∫ x : E4, ‖g x‖ ^ 2 ∂μ) := by
  calc
    ‖G‖ ^ 2 = ∫ z : X, ‖G z‖ ^ 2 ∂ν := (l2_norm_sq ν G).symm
    _ = ∫ z : X, ‖g (xMap z)‖ ^ 2 ∂ν := by
      apply integral_congr_ae
      filter_upwards [hAE] with z hz
      change G z = g (xMap z) at hz
      rw [hz]
    _ = ∫ x : E4, ‖g x‖ ^ 2 ∂(Measure.map xMap ν) :=
      (hEmbed.integral_map (fun x : E4 => ‖g x‖ ^ 2)).symm
    _ = c * (∫ x : E4 in C, ‖g x‖ ^ 2 ∂μ) := by
      simp only [hMeasure.map_eq, integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]
    _ = c * (∫ x : E4, ‖g x‖ ^ 2 ∂μ) := by
      apply congrArg (fun t : ℝ => c * t)
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have h₀ : g x = 0 := notMem_support.mp (fun h => hx (hSupp h))
      simp [h₀]

run_cmd recordBoundary "EXACT_PHYSICAL_DERIVATIVE_ENERGY"

theorem original_same_physical_chart_exact_finite_fourier_error :
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
    let X := UnitAddTorus (Fin 4);
    let V := Fin 4 → ℝ;
    let a := fun _ : Fin 4 => -(1 / 2 : ℝ);
    let w : ℝ := 2 * Real.pi;
    let c : ℝ := (w ^ 4)⁻¹;
    let C : Set E4 := {x | ∀ j, WithLp.ofLp x j ∈ Set.Ioc (-Real.pi) Real.pi};
    let ν : Measure X := volume;
    let μ : Measure E4 := volume;
    let q : X → V := fun z => (UnitAddTorus.measurableEquivPiIoc a z).1;
    let xMap : X → E4 := fun z => WithLp.toLp 2 (w • q z);
    let H := Lp ℂ 2 ν;
    let B : HilbertBasis (Fin 4 → ℤ) ℂ H := UnitAddTorus.mFourierBasis;
    ∀ R : ℕ, 0 < R →
      let M := Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-(R : ℤ)) (R : ℤ));
      ∃ P : H →L[ℂ] H,
        (∀ f : H, P f = ∑ k ∈ M, UnitAddTorus.mFourierCoeff f k • B k) ∧
        (∀ (f : H) (k : Fin 4 → ℤ),
          UnitAddTorus.mFourierCoeff (P f) k =
            if k ∈ M then UnitAddTorus.mFourierCoeff f k else 0) ∧
        (∀ k ∈ M, P (B k) = B k) ∧
        P.comp P = P ∧
        FiniteDimensional ℂ P.range ∧ Module.finrank ℂ P.range ≤ (2 * R + 1) ^ 4 ∧
      (let D := fun (φ : E4 → ℂ) (j : Fin 4) (x : E4) => fderiv ℝ φ x (basis j);
    ∀ (K : Set E4), IsCompact K → K ⊆ C →
      ∀ (χ : E4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      (∀ x ∈ K, χ x = 1 ∧ ∀ j : Fin 4, fderiv ℝ χ x (basis j) = 0) →
      ∀ (u : E4 → ℂ) (g : Fin 4 → E4 → ℂ),
        MemLp u 2 μ → Function.support u ⊆ K →
        (∀ j, MemLp (g j) 2 μ ∧ Function.support (g j) ⊆ K) →
        (∀ (j : Fin 4) (φ : E4 → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          Integrable (fun x : E4 => inner ℂ (φ x) (g j x)) μ ∧
          Integrable (fun x : E4 => inner ℂ (D φ j x) (u x)) μ ∧
          (∫ x : E4, inner ℂ (φ x) (g j x) ∂μ) =
            -(∫ x : E4, inner ℂ (D φ j x) (u x) ∂μ)) →
        ∃ (f : H) (G : Fin 4 → H),
          (fun z : X => f z) =ᵐ[ν] u ∘ xMap ∧
          (∀ j, (fun z : X => G j z) =ᵐ[ν] (g j) ∘ xMap) ∧
          (∀ (j : Fin 4) (k : Fin 4 → ℤ),
            UnitAddTorus.mFourierCoeff (G j) k =
              (Complex.I * (k j : ℂ)) * UnitAddTorus.mFourierCoeff f k) ∧
          (∀ j, ‖G j‖ ^ 2 = c * (∫ x : E4, ‖g j x‖ ^ 2 ∂μ)) ∧
          ‖f - P f‖ ^ 2 ≤ c * ((R : ℝ) ^ 2)⁻¹ *
            (∑ j : Fin 4, ∫ x : E4, ‖g j x‖ ^ 2 ∂μ)) := by
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  dsimp only
  let X := UnitAddTorus (Fin 4)
  let V := Fin 4 → ℝ
  let a := fun _ : Fin 4 => -(1 / 2 : ℝ)
  let w : ℝ := 2 * Real.pi
  let c : ℝ := (w ^ 4)⁻¹
  let C : Set E4 := {x | ∀ j, WithLp.ofLp x j ∈ Ioc (-Real.pi) Real.pi}
  let ν : Measure X := volume
  let μ : Measure E4 := volume
  let q : X → V := fun z => (UnitAddTorus.measurableEquivPiIoc a z).1
  let xMap : X → E4 := fun z => WithLp.toLp 2 (w • q z)
  have hw : 0 < w := mul_pos (by norm_num) Real.pi_pos
  have hc : 0 ≤ c := inv_nonneg.mpr (pow_nonneg hw.le 4)
  intro R hR
  have projections :=
    FourTorusFourierTailFromActualDerivatives.original_four_torus_actual_fourier_cutoff_l2_tail
  dsimp only at projections
  obtain ⟨P, hSum, hCoeff, hFix, hIdem, hFinite, hRank, hTail⟩ := projections R hR
  refine ⟨P, hSum, hCoeff, hFix, hIdem, hFinite, hRank, ?_⟩
  run_tac do
    liftM (recordBoundary "ONE_ORIGINAL_PROJECTION")
  have physical :=
    FourTorusSamePhysicalWeakDerivativeFourierModes.original_four_torus_chart_weak_dirac_derivatives_fourier_modes
  dsimp only at physical
  obtain ⟨hEmbed, hMeasure, _, _, _, _, hMode⟩ := physical
  intro K hK hKC χ hχ hχCompact hPlateau u g hu huSupp hg hWeak
  obtain ⟨f, G, hfAE, hGAE, hModes⟩ :=
    hMode K hK hKC χ hχ hχCompact hPlateau u g hu huSupp hg hWeak
  run_tac do
    liftM (recordBoundary "ACTUAL_SAME_RAW_FOURIER_MODES")
  have hNorm (j : Fin 4) : ‖G j‖ ^ 2 = c * (∫ x : E4, ‖g j x‖ ^ 2 ∂μ) :=
    physical_derivative_norm_sq ν μ C xMap c hc hEmbed hMeasure (G j) (g j) (hGAE j)
      ((hg j).2.trans hKC)
  refine ⟨f, G, hfAE, hGAE, hModes, hNorm, ?_⟩
  calc
    ‖f - P f‖ ^ 2 ≤ ((R : ℝ) ^ 2)⁻¹ * ∑ j : Fin 4, ‖G j‖ ^ 2 := hTail f G hModes
    _ = c * ((R : ℝ) ^ 2)⁻¹ * (∑ j : Fin 4, ∫ x : E4, ‖g j x‖ ^ 2 ∂μ) := by
      simp_rw [hNorm]
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (((R : ℝ) ^ 2)⁻¹) c]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourTorusSamePhysicalChartFiniteFourierError
