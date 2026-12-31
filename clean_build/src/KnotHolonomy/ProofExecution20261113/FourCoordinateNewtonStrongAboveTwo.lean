import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianSymmetry
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonStrongBelowTwo
import KnotHolonomy.ProofExecution20261113.FourCoordinateDualMomentTesting
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.MeanInequalities

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonStrongAboveTwo

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianSymmetry
open KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonStrongBelowTwo
open KnotHolonomy.ProofExecution20261113.FourCoordinateDualMomentTesting
open MeasureTheory Set Filter
open scoped Topology MeasureTheory ContDiff ENNReal BigOperators

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B349:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_25a39222a68e_B349_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B349" then
    IO.FS.withFile "B349_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"








private abbrev μ : Measure E4 := volume
private abbrev H := Lp ℝ 2 μ

private def moment (p : ℝ) (f : E4 → ℝ) : ℝ≥0∞ :=
  ∫⁻ x : E4, ENNReal.ofReal (|f x| ^ p) ∂μ

private theorem ofReal_abs_eq_enorm (r : ℝ) : ENNReal.ofReal |r| = ‖r‖ₑ := by
  rw [← Real.norm_eq_abs, ofReal_norm]

private theorem moment_eq_enorm {p : ℝ} (hp : 0 ≤ p) (f : E4 → ℝ) :
    moment p f = ∫⁻ x : E4, ‖f x‖ₑ ^ p ∂μ := by
  unfold moment
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (f x)) hp, ofReal_abs_eq_enorm]

private theorem moment_finite {p : ℝ} (hp : 0 < p) {f : E4 → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) : moment p f ≠ (⊤ : ℝ≥0∞) := by
  rw [moment_eq_enorm hp.le]
  have hp₀ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp₀
    ENNReal.ofReal_ne_top hf.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hp.le] at h
  exact h.ne

private theorem real_holder_pairing {p q : ℝ} (hpq : p.HolderConjugate q)
    {f g : E4 → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ)
    (hg : MemLp g (ENNReal.ofReal q) μ)
    (hfg : Integrable (fun x : E4 => f x * g x) μ) :
    |∫ x : E4, f x * g x ∂μ| ≤
      (moment p f).toReal ^ (1 / p) * (moment q g).toReal ^ (1 / q) := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have hAbsInt : Integrable (fun x : E4 => |f x * g x|) μ := by
    simpa only [Real.norm_eq_abs] using hfg.norm
  have hProduct :
      ENNReal.ofReal (∫ x : E4, |f x * g x| ∂μ) =
        ∫⁻ x : E4, ‖f x‖ₑ * ‖g x‖ₑ ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hAbsInt
      (Eventually.of_forall fun x => abs_nonneg (f x * g x))]
    apply lintegral_congr
    intro x
    rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg (f x)), ofReal_abs_eq_enorm, ofReal_abs_eq_enorm]
  have hBound : ENNReal.ofReal (∫ x : E4, |f x * g x| ∂μ) ≤
      moment p f ^ (1 / p) * moment q g ^ (1 / q) := by
    rw [hProduct, moment_eq_enorm hp.le f, moment_eq_enorm hq.le g]
    exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
      hf.aestronglyMeasurable.enorm hg.aestronglyMeasurable.enorm
  have hProductFinite : moment p f ^ (1 / p) * moment q g ^ (1 / q) ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le) (moment_finite hp hf)).ne
      (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq.le) (moment_finite hq hg)).ne
  have hIntegralNonneg : 0 ≤ ∫ x : E4, |f x * g x| ∂μ :=
    integral_nonneg fun x => abs_nonneg (f x * g x)
  have hReal := ENNReal.toReal_mono hProductFinite hBound
  have hTriangle : |∫ x : E4, f x * g x ∂μ| ≤ ∫ x : E4, |f x * g x| ∂μ := by
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := μ) (fun x : E4 => f x * g x))
  exact hTriangle.trans (by
    simpa only [ENNReal.toReal_ofReal hIntegralNonneg, ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
      using hReal)

run_cmd recordBoundary "ACTUAL_REAL_HOLDER_PAIRING_AND_FINITE_MOMENTS_END"

private abbrev geometricConstant : ℝ :=
  ((36 / (2 * Real.pi ^ 2)) * (32 : ℝ)) * (2 * μ.real (Metric.ball (0 : E4) 1))

private def belowTwoConstant (q : ℝ) : ℝ :=
  q * (2 * (689 + 4 * geometricConstant) / (q - 1) + 4 / (2 - q))

private theorem belowTwoConstant_nonneg {q : ℝ} (hq₁ : 1 < q) (hq₂ : q < 2) :
    0 ≤ belowTwoConstant q := by
  have hC : 0 ≤ geometricConstant :=
    mul_nonneg (by positivity) (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
  have hBase : 0 ≤ 689 + 4 * geometricConstant := by linarith
  unfold belowTwoConstant
  exact mul_nonneg (by linarith)
    (add_nonneg
      (div_nonneg (mul_nonneg (by norm_num) hBase) (by linarith))
      (div_nonneg (by norm_num) (by linarith)))

private theorem dual_power_bound {p q D : ℝ} (hp : 0 < p) (hD : 0 ≤ D)
    {X : ℝ≥0∞} (hX : X ≠ (⊤ : ℝ≥0∞)) :
    ENNReal.ofReal ((D ^ (1 / q) * X.toReal ^ (1 / p)) ^ p) =
      ENNReal.ofReal (D ^ (p / q)) * X := by
  have hDpow : (D ^ (1 / q)) ^ p = D ^ (p / q) := by
    rw [← Real.rpow_mul hD]
    congr 1
    ring
  have hXpow : (X.toReal ^ (1 / p)) ^ p = X.toReal := by
    rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one]
  rw [Real.mul_rpow (Real.rpow_nonneg hD _) (Real.rpow_nonneg ENNReal.toReal_nonneg _), hDpow, hXpow,
    ENNReal.ofReal_mul (Real.rpow_nonneg hD _), ENNReal.ofReal_toReal hX]


theorem original_newton_hessian_strong_above_two :
  let μ : Measure E4 := volume;
  let H := Lp ℝ 2 μ;
  let A := (36 / (2 * Real.pi ^ 2)) * (32 : ℝ);
  let C := A * (2 * μ.real (Metric.ball (0 : E4) 1));
  ∀ i j : Fin 4, ∃ T : H →L[ℝ] H, ‖T‖ ≤ 1 ∧
    (∀ f : E4 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ hf : MemLp f 2 μ,
      let Φ := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹;
      let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
      let u := fun x : E4 => ∫ y : E4, Φ y * f (x - y) ∂μ;
      (fun x : E4 => (T (hf.toLp f)) x) =ᵐ[μ] D (D u i) j) ∧
    ∀ p : ℝ, 2 < p → ∀ f : H,
      MemLp (fun x : E4 => f x) (ENNReal.ofReal p) μ →
      let q : ℝ := p / (p - 1);
      let D : ℝ := q * (2 * (689 + 4 * C) / (q - 1) + 4 / (2 - q));
      MemLp (fun x : E4 => T f x) (ENNReal.ofReal p) μ ∧
      (∫⁻ x : E4, ENNReal.ofReal (|T f x| ^ p) ∂μ) ≤
        ENNReal.ofReal (D ^ (p / q)) *
          ∫⁻ x : E4, ENNReal.ofReal (|f x| ^ p) ∂μ := by
  dsimp only
  intro i j
  obtain ⟨T, hNorm, hCore, hBelow⟩ := original_newton_hessian_strong_below_two i j
  refine ⟨T, hNorm, hCore, ?_⟩
  intro p hp f hf
  let q : ℝ := p / (p - 1)
  let D : ℝ := belowTwoConstant q
  change MemLp (fun x : E4 => T f x) (ENNReal.ofReal p) μ ∧
    moment p (fun x : E4 => T f x) ≤ ENNReal.ofReal (D ^ (p / q)) * moment p (fun x : E4 => f x)
  have hp₁ : 1 < p := by linarith
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp₁
  have hq₁ : 1 < q := hpq.symm.lt
  have hq₂ : q < 2 := by
    dsimp only [q]
    exact (div_lt_iff₀ (sub_pos.mpr hp₁)).mpr (by linarith)
  have hq₀ : 0 < q := hpq.symm.pos
  have hD : 0 ≤ D := belowTwoConstant_nonneg hq₁ hq₂
  let X : ℝ≥0∞ := moment p (fun x : E4 => f x)
  let M : ℝ := D ^ (1 / q) * X.toReal ^ (1 / p)
  have hM : 0 ≤ M := mul_nonneg (Real.rpow_nonneg hD _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hTesting (h : H) (hh : MemLp (fun x : E4 => h x) (ENNReal.ofReal q) μ) :
      |∫ x : E4, T f x * h x ∂μ| ≤ M * (moment q (fun x : E4 => h x)).toReal ^ (1 / q) := by
    let Y : ℝ≥0∞ := moment q (fun x : E4 => h x)
    let Z : ℝ≥0∞ := moment q (fun x : E4 => T h x)
    change |∫ x : E4, T f x * h x ∂μ| ≤ M * Y.toReal ^ (1 / q)
    have hSymm := original_newton_hessian_real_l2_symmetry i j T hCore f h
    have hOriginal := hBelow q hq₁ hq₂ h hh
    have hStrong : Z ≤ ENNReal.ofReal D * Y := hOriginal.2
    have hY : Y ≠ (⊤ : ℝ≥0∞) := moment_finite hq₀ hh
    have hReal : Z.toReal ≤ D * Y.toReal := by
      have hFinite : ENNReal.ofReal D * Y ≠ (⊤ : ℝ≥0∞) :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hY
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD] using
        ENNReal.toReal_mono hFinite hStrong
    rw [hSymm.2.2]
    calc
      _ ≤ X.toReal ^ (1 / p) * Z.toReal ^ (1 / q) :=
        real_holder_pairing hpq hf hOriginal.1 hSymm.2.1
      _ ≤ X.toReal ^ (1 / p) * (D * Y.toReal) ^ (1 / q) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ENNReal.toReal_nonneg hReal (one_div_nonneg.mpr hq₀.le))
          (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      _ = M * Y.toReal ^ (1 / q) := by
        rw [Real.mul_rpow hD ENNReal.toReal_nonneg]
        dsimp only [M]
        ac_rfl
  have hDual := original_real_l2_dual_test_controls_lp_moment p hp (T f) M hM hTesting
  have hX : X ≠ (⊤ : ℝ≥0∞) := moment_finite hpq.pos hf
  exact ⟨hDual.1, hDual.2.trans_eq (dual_power_bound hpq.pos hD hX)⟩

run_cmd recordBoundary "ACTUAL_SAME_HESSIAN_LP_ABOVE_TWO_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonStrongAboveTwo
