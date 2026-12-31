import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourTorusSamePhysicalChartFiniteFourierError
import KnotHolonomy.ProofExecution20261113.DenseActualGraphFourierReadoutExtension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

set_option linter.ambiguousOpen false
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.ActualFourierChartsDenseGraphApproximationFamily

universe u v

open MeasureTheory
open Set
open Complex
open Function
open UnitAddTorus
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators
open scoped ENNReal
open scoped _root_.Topology
open scoped InnerProductSpace
open scoped ContDiff

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B517:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_1a4d593d5080_B517_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B517" then
    IO.FS.withFile "B517_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

theorem original_same_physical_chart_readout_family_gives_quartic_rank_approximations :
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
    let W := Lp ℂ 2 ν;
    let D := fun (φ : E4 → ℂ) (j : Fin 4) (x : E4) => fderiv ℝ φ x (basis j);
    ∀ (G : Type u) (H : Type v) [NormedAddCommGroup G] [NormedSpace ℂ G]
      [NormedAddCommGroup H] [NormedSpace ℂ H]
      (S : Submodule ℂ G), Dense (S : Set G) →
    ∀ (m : ℕ) (j : G →L[ℂ] H) (R₀ : Fin m → S →L[ℂ] W) (E : Fin m → W →L[ℂ] H),
      (∀ z : S, j (z : G) = ∑ i : Fin m, E i (R₀ i z)) →
    ∀ (K : Fin m → Set E4) (χ : Fin m → E4 → ℝ),
      (∀ i, IsCompact (K i) ∧ K i ⊆ C ∧ ContDiff ℝ ∞ (χ i) ∧ HasCompactSupport (χ i) ∧
        ∀ x ∈ K i, χ i x = 1 ∧ ∀ l : Fin 4, fderiv ℝ (χ i) x (basis l) = 0) →
    ∀ (u₀ : Fin m → S → E4 → ℂ) (g : Fin m → S → Fin 4 → E4 → ℂ) (M : Fin m → ℝ),
      (∀ i, 0 ≤ M i) →
      (∀ i z,
        MemLp (u₀ i z) 2 μ ∧ Function.support (u₀ i z) ⊆ K i ∧
        (∀ l, MemLp (g i z l) 2 μ ∧ Function.support (g i z l) ⊆ K i) ∧
        (∀ (l : Fin 4) (φ : E4 → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          Integrable (fun x : E4 => inner ℂ (φ x) (g i z l x)) μ ∧
          Integrable (fun x : E4 => inner ℂ (D φ l x) (u₀ i z x)) μ ∧
          (∫ x : E4, inner ℂ (φ x) (g i z l x) ∂μ) =
            -(∫ x : E4, inner ℂ (D φ l x) (u₀ i z x) ∂μ)) ∧
        ((fun t : X => R₀ i z t) =ᵐ[ν] (u₀ i z) ∘ xMap) ∧
        (∑ l : Fin 4, ∫ x : E4, ‖g i z l x‖ ^ 2 ∂μ) ≤ M i * ‖z‖ ^ 2) →
      let C₀ := ∑ i : Fin m, ‖E i‖ * Real.sqrt (c * M i);
      0 ≤ C₀ ∧ ∃ (A : ℕ → G →L[ℂ] H),
        (∀ r : ℕ, FiniteDimensional ℂ (A r).range) ∧
        (∀ r : ℕ, 1 ≤ r → Module.finrank ℂ (A r).range ≤ m * (2 * r + 1) ^ 4) ∧
        ∀ r : ℕ, 1 ≤ r → ∀ z : G, ‖j z - A r z‖ ≤ (C₀ / (r : ℝ)) * ‖z‖ := by
  classical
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
  let q : X → V := fun t => (UnitAddTorus.measurableEquivPiIoc a t).1
  let xMap : X → E4 := fun t => WithLp.toLp 2 (w • q t)
  let W := Lp ℂ 2 ν
  intro G H _ _ _ _ S hS m j R₀ E hRecon K χ hK u₀ g M hM hFields
  let C₀ : ℝ := ∑ i : Fin m, ‖E i‖ * Real.sqrt (c * M i)
  have hc : 0 ≤ c := inv_nonneg.mpr (pow_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) 4)
  obtain ⟨R, _, _, hApprox⟩ :=
    DenseActualGraphFourierReadoutExtension.original_finite_fourier_readouts_and_error_extend_from_same_dense_graph
      G H W S hS m j R₀ E hRecon
  run_tac do
    liftM (recordBoundary "SAME_DENSE_EXTENSION")
  have hPhysical :=
    FourTorusSamePhysicalChartFiniteFourierError.original_same_physical_chart_exact_finite_fourier_error
  dsimp only at hPhysical
  have hPositive (r : ℕ) (hr : 1 ≤ r) :
      ∃ T : G →L[ℂ] H, FiniteDimensional ℂ T.range ∧
        Module.finrank ℂ T.range ≤ m * (2 * r + 1) ^ 4 ∧
        ∀ z : G, ‖j z - T z‖ ≤ (C₀ / (r : ℝ)) * ‖z‖ := by
    have hrNat : 0 < r := hr
    have hrReal : 0 < (r : ℝ) := by exact_mod_cast hrNat
    obtain ⟨P, _, _, _, _, hPFinite, hPRank, hTail⟩ := hPhysical r hrNat
    letI : FiniteDimensional ℂ P.range := hPFinite
    let ε (i : Fin m) : ℝ := Real.sqrt (c * M i) / (r : ℝ)
    have hε (i : Fin m) : 0 ≤ ε i := div_nonneg (Real.sqrt_nonneg _) hrReal.le
    have hCoreError (i : Fin m) (z : S) : ‖R₀ i z - P (R₀ i z)‖ ≤ ε i * ‖z‖ := by
      obtain ⟨hComp, hBox, hSmooth, hCompactMask, hPlateau⟩ := hK i
      obtain ⟨hu, huSupp, hg, hWeak, hRaw, hEnergy⟩ := hFields i z
      obtain ⟨f, F, hf, _, _, _, hEstimate⟩ :=
        hTail (K i) hComp hBox (χ i) hSmooth hCompactMask hPlateau (u₀ i z) (g i z)
          hu huSupp hg hWeak
      have hSame : f = R₀ i z := Lp.ext (hf.trans hRaw.symm)
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hε i) (norm_nonneg _))).mp
      calc
        ‖R₀ i z - P (R₀ i z)‖ ^ 2 ≤
            c * ((r : ℝ) ^ 2)⁻¹ * (∑ l : Fin 4, ∫ x : E4, ‖g i z l x‖ ^ 2 ∂μ) := by
          simpa only [hSame] using hEstimate
        _ ≤ c * ((r : ℝ) ^ 2)⁻¹ * (M i * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hEnergy (mul_nonneg hc (inv_nonneg.mpr (sq_nonneg _)))
        _ = (ε i * ‖z‖) ^ 2 := by
          change _ = (Real.sqrt (c * M i) / (r : ℝ) * ‖z‖) ^ 2
          rw [mul_pow, div_pow, Real.sq_sqrt (mul_nonneg hc (hM i)), div_eq_mul_inv]
          ring
    run_tac do
      liftM (recordBoundary "ONE_ACTUAL_PROJECTION_AND_CORE_ERROR")
    obtain ⟨T, _, hTFinite, hTRank, hTError⟩ := hApprox P ε hε hCoreError
    have hScale : (∑ i : Fin m, ‖E i‖ * ε i) = C₀ / (r : ℝ) := by
      change (∑ i : Fin m, ‖E i‖ * (Real.sqrt (c * M i) / (r : ℝ))) =
        (∑ i : Fin m, ‖E i‖ * Real.sqrt (c * M i)) / (r : ℝ)
      simp only [div_eq_mul_inv, ← mul_assoc, Finset.sum_mul]
    refine ⟨T, hTFinite, hTRank.trans (Nat.mul_le_mul_left m hPRank), ?_⟩
    intro z
    simpa only [hScale] using hTError z
  run_tac do
    liftM (recordBoundary "ORIGINAL_QUARTIC_RANK_AND_RECIPROCAL_ERROR")
  let A (r : ℕ) : G →L[ℂ] H :=
    if hr : 1 ≤ r then Classical.choose (hPositive r hr) else 0
  have hChosen (r : ℕ) (hr : 1 ≤ r) :
      FiniteDimensional ℂ (A r).range ∧
        Module.finrank ℂ (A r).range ≤ m * (2 * r + 1) ^ 4 ∧
        ∀ z : G, ‖j z - A r z‖ ≤ (C₀ / (r : ℝ)) * ‖z‖ := by
    have hEval : A r = Classical.choose (hPositive r hr) := dite_eq_left hr
    exact Eq.mpr (congrArg (fun T : G →L[ℂ] H =>
      FiniteDimensional ℂ T.range ∧
        Module.finrank ℂ T.range ≤ m * (2 * r + 1) ^ 4 ∧
        ∀ z : G, ‖j z - T z‖ ≤ (C₀ / (r : ℝ)) * ‖z‖) hEval)
      (Classical.choose_spec (hPositive r hr))
  have hC₀ : 0 ≤ C₀ :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  refine ⟨hC₀, A, ?_, (fun r hr => (hChosen r hr).2.1), (fun r hr => (hChosen r hr).2.2)⟩
  intro r
  by_cases hr : 1 ≤ r
  · exact (hChosen r hr).1
  · have hZero : FiniteDimensional ℂ (0 : G →L[ℂ] H).range := by
      change FiniteDimensional ℂ (LinearMap.range (0 : G →ₗ[ℂ] H))
      rw [LinearMap.range_zero]
      infer_instance
    have hEval : A r = 0 := dite_eq_right hr
    exact Eq.mpr (congrArg (fun T : G →L[ℂ] H => FiniteDimensional ℂ T.range) hEval) hZero

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.ActualFourierChartsDenseGraphApproximationFamily
