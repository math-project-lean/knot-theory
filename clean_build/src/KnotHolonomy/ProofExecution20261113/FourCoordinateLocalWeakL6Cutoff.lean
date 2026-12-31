import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateLocalWeakL6Cutoff

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter
open scoped MeasureTheory Topology ContDiff ENNReal NNReal Pointwise BigOperators BoundedContinuousFunction InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B426:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f6a729b58674_B426_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B426" then
    IO.FS.withFile "B426_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev chartVolume : Measure E4 := volume

private abbrev directional (f : E4 → ℝ) (j : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ f x (basis j)

private abbrev localWeakDerivative (O : Set E4) (j : Fin 4) (u g : E4 → ℝ) : Prop :=
  ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
    Integrable (fun x : E4 => g x * φ x) chartVolume ∧
    Integrable (fun x : E4 => u x * directional φ j x) chartVolume ∧
    (∫ x : E4, g x * φ x ∂chartVolume) =
      -(∫ x : E4, u x * directional φ j x ∂chartVolume)

private abbrev l6 (f : E4 → ℝ) : ℝ := (eLpNorm f 6 chartVolume).toReal

private abbrev l6On (O : Set E4) (f : E4 → ℝ) : ℝ :=
  (eLpNorm f 6 (chartVolume.restrict O)).toReal

private abbrev essentialBound (f : E4 → ℝ) : ℝ := (eLpNorm f ∞ chartVolume).toReal

private theorem directional_smooth {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 4) :
    ContDiff ℝ ∞ (directional f j) :=
  (ContinuousLinearMap.apply ℝ ℝ (basis j)).contDiff.comp (hf.fderiv_right (by simp))

private theorem directional_mul {f g : E4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (j : Fin 4) (x : E4) :
    directional (fun y => f y * g y) j x =
      f x * directional g j x + directional f j x * g x := by
  unfold directional
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

private theorem local_multiplier {O : Set E4} (hO : MeasurableSet O)
    {a f : E4 → ℝ} (ha : MemLp a ∞ chartVolume) (haO : tsupport a ⊆ O)
    (hf : MemLp f 6 (chartVolume.restrict O)) :
    MemLp (fun x => a x * f x) 6 chartVolume ∧
      l6 (fun x => a x * f x) ≤ essentialBound a * l6On O f := by
  have hfInd : MemLp (O.indicator f) 6 chartVolume :=
    (memLp_indicator_iff_restrict hO).2 hf
  have hProduct : MemLp (fun x => a x * O.indicator f x) 6 chartVolume :=
    ha.fun_mul hfInd
  have hBound : eLpNorm (fun x => a x * O.indicator f x) 6 chartVolume ≤
      eLpNorm a ∞ chartVolume * eLpNorm (O.indicator f) 6 chartVolume :=
    eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos
      (φ := a) (f := O.indicator f) 6 (by norm_num)
  have hEq : (fun x => a x * O.indicator f x) = fun x => a x * f x := by
    funext x
    by_cases hx : x ∈ O
    · rw [indicator_of_mem hx]
    · have hz : a x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (haO h))
      rw [hz, zero_mul, zero_mul]
  rw [hEq] at hProduct hBound
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hO] at hBound
  refine ⟨hProduct, ?_⟩
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ha.eLpNorm_ne_top hf.eLpNorm_ne_top)
    hBound).trans_eq ENNReal.toReal_mul

private theorem l6_add_le {f g : E4 → ℝ}
    (hf : MemLp f 6 chartVolume) (hg : MemLp g 6 chartVolume) :
    l6 (fun x => f x + g x) ≤ l6 f + l6 g := by
  have h := eLpNorm_add_le (μ := chartVolume) (f := f) (g := g)
    (show (1 : ℝ≥0∞) ≤ 6 by norm_num)
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    h).trans_eq (ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top)

run_cmd recordBoundary "ACTUAL_RESTRICTED_INDICATOR_L6_BOUND_READY"

private theorem integrable_compact_pair {f φ : E4 → ℝ}
    (hf : MemLp f 6 chartVolume) (hφ : Continuous φ) (hφC : HasCompactSupport φ) :
    Integrable (fun x => f x * φ x) chartVolume := by
  have hφTop : MemLp φ ∞ chartVolume := hφ.memLp_of_hasCompactSupport hφC
  have hProduct : MemLp (fun x => f x * φ x) 6 chartVolume := hf.fun_mul hφTop
  have hK : IsCompact (tsupport φ) := hφC
  refine memLp_one_iff_integrable.mp (hProduct.mono_exponent_of_measure_support_ne_top
    (s := tsupport φ) ?_ hK.measure_lt_top.ne (by norm_num))
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

private theorem cutoff_weak_derivative {O : Set E4} {χ u g : E4 → ℝ} (j : Fin 4)
    (hχ : ContDiff ℝ ∞ χ) (hχC : HasCompactSupport χ) (hχO : tsupport χ ⊆ O)
    (hWeak : localWeakDerivative O j u g)
    (hU : MemLp (fun x => χ x * u x) 6 chartVolume)
    (hG : MemLp (fun x => χ x * g x) 6 chartVolume)
    (hCross : MemLp (fun x => directional χ j x * u x) 6 chartVolume) :
    localWeakDerivative Set.univ j (fun x => χ x * u x)
      (fun x => χ x * g x + directional χ j x * u x) := by
  intro φ hφ hφC _
  let ψ : E4 → ℝ := fun x => χ x * φ x
  have hψ : ContDiff ℝ ∞ ψ := hχ.mul hφ
  have hψC : HasCompactSupport ψ := hχC.mul_right
  have hψO : tsupport ψ ⊆ O := tsupport_mul_subset_left.trans hχO
  have hL : Integrable (fun x : E4 => (χ x * g x) * φ x) chartVolume :=
    integrable_compact_pair hG hφ.continuous hφC
  have hR : Integrable (fun x : E4 => (χ x * u x) * directional φ j x) chartVolume :=
    integrable_compact_pair hU (directional_smooth hφ j).continuous
      (HasCompactSupport.fderiv_apply ℝ hφC (basis j))
  have hC : Integrable (fun x : E4 => (directional χ j x * u x) * φ x) chartVolume :=
    integrable_compact_pair hCross hφ.continuous hφC
  have hNewLeft : Integrable (fun x : E4 => (χ x * g x + directional χ j x * u x) * φ x)
      chartVolume :=
    integrable_compact_pair (hG.add hCross) hφ.continuous hφC
  have hLeftForm :
      (fun x : E4 => g x * ψ x) = (fun x : E4 => (χ x * g x) * φ x) := by
    funext x
    dsimp [ψ]
    ring
  have hRightForm :
      (fun x : E4 => u x * directional ψ j x) =
        (fun x : E4 => (χ x * u x) * directional φ j x + (directional χ j x * u x) * φ x) := by
    funext x
    change u x * directional (fun y => χ y * φ y) j x = _
    rw [directional_mul hχ hφ]
    ring
  have hEq := (hWeak ψ hψ hψC hψO).2.2
  rw [hLeftForm, hRightForm, integral_add hR hC] at hEq
  refine ⟨hNewLeft, hR, ?_⟩
  have hNewLeftForm : (fun x : E4 => (χ x * g x + directional χ j x * u x) * φ x) =
      (fun x : E4 => (χ x * g x) * φ x + (directional χ j x * u x) * φ x) := by
    funext x
    exact add_mul _ _ _
  rw [hNewLeftForm, integral_add hL hC]
  linarith only [hEq]

run_cmd recordBoundary "ORIGINAL_GLOBAL_WEAK_TEST_PRODUCT_READY"

theorem original_local_w16_real_cutoff_with_exact_derivative :
let μ : Measure E4 := volume;
  let LocWD := fun (O : Set E4) (i : Fin 4) (u v : E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Integrable (fun x : E4 => v x * φ x) μ ∧
      Integrable (fun x : E4 => u x * fderiv ℝ φ x (basis i)) μ ∧
      (∫ x : E4, v x * φ x ∂μ) = -(∫ x : E4, u x * fderiv ℝ φ x (basis i) ∂μ);
  ∀ (O : Set E4), IsOpen O →
  ∀ (χ : E4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
    ∃ Cχ : ℝ, 0 < Cχ ∧
  ∀ (u : E4 → ℝ) (g : Fin 4 → E4 → ℝ),
    MemLp u 6 (μ.restrict O) → (∀ i, MemLp (g i) 6 (μ.restrict O) ∧ LocWD O i u (g i)) →
    let v := fun x : E4 => χ x * u x;
    let h := fun (i : Fin 4) (x : E4) => χ x * g i x + fderiv ℝ χ x (basis i) * u x;
    MemLp v 6 μ ∧ Function.support v ⊆ tsupport χ ∧
    (∀ i, MemLp (h i) 6 μ ∧ Function.support (h i) ⊆ tsupport χ ∧ LocWD Set.univ i v (h i)) ∧
    ((eLpNorm v 6 μ).toReal + ∑ i : Fin 4, (eLpNorm (h i) 6 μ).toReal ≤
      Cχ * ((eLpNorm u 6 (μ.restrict O)).toReal +
        ∑ i : Fin 4, (eLpNorm (g i) 6 (μ.restrict O)).toReal)) := by
  dsimp only
  intro O hO χ hχ hχC hχO
  let a := essentialBound χ
  let b : Fin 4 → ℝ := fun j => essentialBound (directional χ j)
  let Cχ := 1 + a + ∑ j : Fin 4, b j
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb (j : Fin 4) : 0 ≤ b j := ENNReal.toReal_nonneg
  have hbSum : 0 ≤ ∑ j : Fin 4, b j := Finset.sum_nonneg (fun j _ => hb j)
  have hCχ : 0 < Cχ := by
    dsimp only [Cχ]
    linarith
  refine ⟨Cχ, hCχ, ?_⟩
  intro u g hu hg
  let v : E4 → ℝ := fun x => χ x * u x
  let h : Fin 4 → E4 → ℝ := fun j x => χ x * g j x + directional χ j x * u x
  change MemLp v 6 chartVolume ∧ Function.support v ⊆ tsupport χ ∧
    (∀ j, MemLp (h j) 6 chartVolume ∧ Function.support (h j) ⊆ tsupport χ ∧
      localWeakDerivative Set.univ j v (h j)) ∧
    l6 v + (∑ j : Fin 4, l6 (h j)) ≤ Cχ * (l6On O u + ∑ j : Fin 4, l6On O (g j))
  have hχTop : MemLp χ ∞ chartVolume := hχ.continuous.memLp_of_hasCompactSupport hχC
  have hDχTop (j : Fin 4) : MemLp (directional χ j) ∞ chartVolume :=
    (directional_smooth hχ j).continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.fderiv_apply ℝ hχC (basis j))
  have hDsubset (j : Fin 4) : tsupport (directional χ j) ⊆ tsupport χ :=
    tsupport_fderiv_apply_subset ℝ (basis j)
  obtain ⟨hv, hvBound⟩ := local_multiplier hO.measurableSet hχTop hχO hu
  have hgProduct (j : Fin 4) :=
    local_multiplier hO.measurableSet hχTop hχO (hg j).1
  have huProduct (j : Fin 4) :=
    local_multiplier hO.measurableSet (hDχTop j) ((hDsubset j).trans hχO) hu
  have hvSupport : Function.support v ⊆ tsupport χ := by
    apply Function.support_subset_iff'.2
    intro x hx
    change χ x * u x = 0
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hhSupport (j : Fin 4) : Function.support (h j) ⊆ tsupport χ := by
    apply Function.support_subset_iff'.2
    intro x hx
    have hχZero : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hDZero : directional χ j x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm => hx (hDsubset j hm))
    simp [h, hχZero, hDZero]
  refine ⟨hv, hvSupport, fun j => ⟨(hgProduct j).1.add (huProduct j).1, hhSupport j, ?_⟩, ?_⟩
  · exact cutoff_weak_derivative j hχ hχC hχO (hg j).2 hv (hgProduct j).1 (huProduct j).1
  have hEach (j : Fin 4) :
      l6 (h j) ≤ a * l6On O (g j) + b j * l6On O u := by
    exact (l6_add_le (hgProduct j).1 (huProduct j).1).trans
      (add_le_add (hgProduct j).2 (huProduct j).2)
  have hSum :
      (∑ j : Fin 4, l6 (h j)) ≤
        a * (∑ j : Fin 4, l6On O (g j)) + (∑ j : Fin 4, b j) * l6On O u := by
    calc
      _ ≤ ∑ j : Fin 4, (a * l6On O (g j) + b j * l6On O u) :=
        Finset.sum_le_sum (fun j _ => hEach j)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  have hU0 : 0 ≤ l6On O u := ENNReal.toReal_nonneg
  have hG0 : 0 ≤ ∑ j : Fin 4, l6On O (g j) :=
    Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  have hCoeffU : a + (∑ j : Fin 4, b j) ≤ Cχ := by dsimp only [Cχ]; linarith
  have hCoeffG : a ≤ Cχ := by dsimp only [Cχ]; linarith
  calc
    _ ≤ a * l6On O u +
        (a * (∑ j : Fin 4, l6On O (g j)) + (∑ j : Fin 4, b j) * l6On O u) :=
      add_le_add hvBound hSum
    _ = (a + (∑ j : Fin 4, b j)) * l6On O u + a * (∑ j : Fin 4, l6On O (g j)) := by ring
    _ ≤ Cχ * l6On O u + Cχ * (∑ j : Fin 4, l6On O (g j)) :=
       add_le_add (mul_le_mul_of_nonneg_right hCoeffU hU0) (mul_le_mul_of_nonneg_right hCoeffG hG0)
    _ = _ := by ring

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateLocalWeakL6Cutoff
