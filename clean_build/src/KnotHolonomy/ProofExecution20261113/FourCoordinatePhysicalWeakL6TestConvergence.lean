import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalWeakL6TestConvergence

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter
open scoped _root_.Topology ENNReal

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B441:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c0192e3b1c51_B441_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B441" then
    IO.FS.withFile "B441_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev dualExp : ℝ≥0∞ := 6 / 5

private theorem six_dual_conjugate : ENNReal.HolderConjugate 6 dualExp := by
  rw [ENNReal.holderConjugate_iff]
  change (6 : ℝ≥0∞)⁻¹ + ((6 : ℝ≥0∞) / 5)⁻¹ = 1
  rw [ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  calc
    (6 : ℝ≥0∞)⁻¹ + 5 / 6 = (6 : ℝ≥0∞)⁻¹ * (1 + 5) := by
      rw [mul_add, mul_one, ENNReal.div_eq_inv_mul]
    _ = 1 := by
      rw [show (1 + 5 : ℝ≥0∞) = 6 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

local instance sixDualConjugacy : ENNReal.HolderConjugate 6 dualExp := six_dual_conjugate

local instance sixDualAtLeastOne : Fact (1 ≤ dualExp) :=
  ⟨ENNReal.HolderConjugate.one_le dualExp 6⟩

private abbrev pairing (ν : Measure E4) (u φ : E4 → ℝ) : ℝ :=
  ∫ x : E4, u x * φ x ∂ν

private theorem holder_pairing {ν : Measure E4} {u φ : E4 → ℝ}
    (hu : MemLp u 6 ν) (hφ : MemLp φ dualExp ν) :
    Integrable (fun x => u x * φ x) ν ∧
      ‖pairing ν u φ‖ ≤ (eLpNorm u 6 ν).toReal * (eLpNorm φ dualExp ν).toReal := by
  let product : E4 → ℝ := fun x => u x * φ x
  have hProduct : MemLp product 1 ν :=
    (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hu hφ
  have hIntegrable : Integrable product ν := memLp_one_iff_integrable.mp hProduct
  have hHolder : eLpNorm product 1 ν ≤ eLpNorm u 6 ν * eLpNorm φ dualExp ν :=
    eLpNorm_smul_le_mul_eLpNorm_of_pos (μ := ν) (φ := u) (f := φ)
      (p := 6) (q := dualExp) (r := 1) (by norm_num)
  refine ⟨hIntegrable, ?_⟩
  calc
    ‖pairing ν u φ‖ ≤ ‖hProduct.toLp product‖ := by
      change ‖∫ x, product x ∂ν‖ ≤ _
      rw [MeasureTheory.integral_eq _ hIntegrable]
      exact L1.norm_integral_le _
    _ = (eLpNorm product 1 ν).toReal := Lp.norm_toLp _ _
    _ ≤ _ := (ENNReal.toReal_mono (ENNReal.mul_ne_top hu.eLpNorm_ne_top hφ.eLpNorm_ne_top)
      hHolder).trans_eq ENNReal.toReal_mul

private theorem pairing_test_error {ν : Measure E4} {u ψ φ : E4 → ℝ} {M : ℝ}
    (hu : MemLp u 6 ν) (hBound : (eLpNorm u 6 ν).toReal ≤ M)
    (hψ : MemLp ψ dualExp ν) (hφ : MemLp φ dualExp ν) :
    ‖pairing ν u ψ - pairing ν u φ‖ ≤
      M * (eLpNorm (fun x => ψ x - φ x) dualExp ν).toReal := by
  have hψInt := (holder_pairing hu hψ).1
  have hφInt := (holder_pairing hu hφ).1
  have hSub : pairing ν u ψ - pairing ν u φ = pairing ν u (fun x => ψ x - φ x) := by
    change (∫ x, u x * ψ x ∂ν) - (∫ x, u x * φ x ∂ν) =
      ∫ x, u x * (ψ x - φ x) ∂ν
    rw [← integral_sub hψInt hφInt]
    exact integral_congr_ae (Eventually.of_forall fun x => (mul_sub (u x) (ψ x) (φ x)).symm)
  rw [hSub]
  exact ((holder_pairing hu (hψ.sub hφ)).2).trans
    (mul_le_mul_of_nonneg_right hBound ENNReal.toReal_nonneg)

run_cmd recordBoundary "EXACT_PHYSICAL_HOLDER_PAIRING_AND_INTEGRABILITY_READY"

private theorem simple_to_dual_approximation {ν : Measure E4} [IsFiniteMeasure ν]
    {ψ : E4 → ℝ} (hψ : MemLp ψ dualExp ν) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : E4 → ℝ, MemLp φ 2 ν ∧ MemLp φ dualExp ν ∧
      (eLpNorm (fun x => ψ x - φ x) dualExp ν).toReal < δ := by
  have hDualFinite : dualExp ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  obtain ⟨q, hq⟩ :=
    (Lp.simpleFunc.denseRange (E := ℝ) (μ := ν) (p := dualExp) hDualFinite).exists_dist_lt
      (hψ.toLp ψ) hδ
  let φ : E4 → ℝ := Lp.simpleFunc.toSimpleFunc q
  have hφ₂ : MemLp φ 2 ν := (Lp.simpleFunc.toSimpleFunc q).memLp_of_isFiniteMeasure 2 ν
  have hφq : MemLp φ dualExp ν := Lp.simpleFunc.memLp q
  have hEq : (fun x => ψ x - φ x) =ᵐ[ν] ⇑(hψ.toLp ψ - (q : Lp ℝ dualExp ν)) := by
    filter_upwards [hψ.coeFn_toLp, Lp.simpleFunc.toSimpleFunc_eq_toFun q,
      Lp.coeFn_sub (hψ.toLp ψ) (q : Lp ℝ dualExp ν)] with x hx hxq hSub
    change ψ x - Lp.simpleFunc.toSimpleFunc q x = _
    rw [hSub, Pi.sub_apply, hx, ← hxq]
  refine ⟨φ, hφ₂, hφq, ?_⟩
  rw [eLpNorm_congr_ae hEq, ← Lp.norm_def, ← dist_eq_norm]
  exact hq

run_cmd recordBoundary "ACTUAL_SIMPLE_FUNCTION_L2_DENSITY_READY"

private theorem tested_convergence {ν : Measure E4} [IsFiniteMeasure ν]
    (f : ℕ → Lp ℝ 2 ν) (g : Lp ℝ 2 ν) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ n, MemLp (⇑(f n)) 6 ν ∧ (eLpNorm (⇑(f n)) 6 ν).toReal ≤ M)
    (hg : MemLp (⇑g) 6 ν) (hgBound : (eLpNorm (⇑g) 6 ν).toReal ≤ M)
    (hWeak : ∀ φ : Lp ℝ 2 ν, Tendsto (fun n => pairing ν (f n) φ) atTop
      (𝓝 (pairing ν g φ)))
    (ψ : E4 → ℝ) (hψ : MemLp ψ dualExp ν) :
    Tendsto (fun n => pairing ν (f n) ψ) atTop (𝓝 (pairing ν g ψ)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := (ε / 3) / (1 + M)
  have hδ : 0 < δ := div_pos (by positivity) (by positivity)
  obtain ⟨φ, hφ₂, hφq, hApprox⟩ := simple_to_dual_approximation hψ hδ
  have hPairEq (u : E4 → ℝ) : pairing ν u (hφ₂.toLp φ) = pairing ν u φ := by
    apply integral_congr_ae
    filter_upwards [hφ₂.coeFn_toLp] with x hx
    rw [hx]
  have hφLimit : Tendsto (fun n => pairing ν (f n) φ) atTop (𝓝 (pairing ν g φ)) := by
    simpa only [hPairEq] using hWeak (hφ₂.toLp φ)
  have hMiddle := Metric.tendsto_nhds.1 hφLimit (ε / 3) (by positivity)
  have hApproxBound : M * (eLpNorm (fun x => ψ x - φ x) dualExp ν).toReal ≤ ε / 3 := by
    calc
      _ ≤ M * δ := mul_le_mul_of_nonneg_left hApprox.le hM
      _ ≤ (1 + M) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε / 3 := by dsimp only [δ]; field_simp
  filter_upwards [hMiddle] with n hn
  rw [dist_eq_norm] at hn ⊢
  have hF := (pairing_test_error (hf n).1 (hf n).2 hψ hφq).trans hApproxBound
  have hG := (pairing_test_error hg hgBound hψ hφq).trans hApproxBound
  have hLast : ‖pairing ν g φ - pairing ν g ψ‖ ≤ ε / 3 := by
    rw [norm_sub_rev]
    exact hG
  have hSplit : pairing ν (f n) ψ - pairing ν g ψ =
      (pairing ν (f n) ψ - pairing ν (f n) φ) +
        (pairing ν (f n) φ - pairing ν g φ) + (pairing ν g φ - pairing ν g ψ) := by ring
  rw [hSplit]
  calc
    _ ≤ (‖pairing ν (f n) ψ - pairing ν (f n) φ‖ +
          ‖pairing ν (f n) φ - pairing ν g φ‖) + ‖pairing ν g φ - pairing ν g ψ‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε := by linarith

run_cmd recordBoundary "SAME_SEQUENCE_ALL_DUAL_TEST_LIMIT_READY"

theorem original_weak_L2_test_convergence_gives_all_physical_L6_dual_tests :
let μ : Measure E4 := volume;
  ∀ (K : Set E4), IsCompact K →
  let μK := μ.restrict K;
  let L := Lp ℝ 2 μK;
  ∀ (f : ℕ → L) (g : L) (M : ℝ), 0 ≤ M →
    (∀ n, MemLp (fun x : E4 => f n x) 6 μK ∧
      (eLpNorm (fun x : E4 => f n x) 6 μK).toReal ≤ M) →
    MemLp (fun x : E4 => g x) 6 μK →
    (eLpNorm (fun x : E4 => g x) 6 μK).toReal ≤ M →
    (∀ φ : L, Tendsto (fun n => ∫ x : E4, f n x * φ x ∂μK) atTop
      (𝓝 (∫ x : E4, g x * φ x ∂μK))) →
    ∀ ψ : E4 → ℝ, MemLp ψ ((6 : ℝ≥0∞) / 5) μK →
      (∀ n, Integrable (fun x : E4 => f n x * ψ x) μK) ∧
      Integrable (fun x : E4 => g x * ψ x) μK ∧
      Tendsto (fun n => ∫ x : E4, f n x * ψ x ∂μK) atTop
        (𝓝 (∫ x : E4, g x * ψ x ∂μK)) := by
  intro μ K hK μK L f g M hM hf hg hgBound hWeak ψ hψ
  let : IsFiniteMeasure μK := ⟨by
    change μ.restrict K Set.univ < ∞
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hK.measure_lt_top⟩
  exact ⟨fun n => (holder_pairing (hf n).1 hψ).1, (holder_pairing hg hψ).1,
    tested_convergence f g M hM hf hg hgBound hWeak ψ hψ⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalWeakL6TestConvergence
