import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonPotentialLimit
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonPotentialPairing

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonPotentialLimit
open MeasureTheory Set Filter
open scoped Topology MeasureTheory ENNReal

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B341:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ef1cf13f10bd_B341_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B341" then
    IO.FS.withFile "B341_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"





private abbrev μ : Measure E4 := volume

private def potential (y : E4) : ℝ := -(1 / (4 * Real.pi ^ 2)) * (‖y‖ ^ 2)⁻¹

private def applyPotential (f : E4 → ℝ) (x : E4) : ℝ :=
  ∫ y : E4, potential y * f (x - y) ∂μ

private def productKernel (f g : E4 → ℝ) (z : E4 × E4) : ℝ :=
  potential z.2 * f (z.1 - z.2) * g z.1

private theorem potential_measurable : Measurable potential :=
  measurable_const.mul ((continuous_norm.measurable.pow_const 2).inv)

private theorem potential_even (y : E4) : potential (-y) = potential y := by
  simp only [potential, norm_neg]

private theorem volume_neg_invariant : μ.IsNegInvariant := by
  refine ⟨?_⟩
  exact (LinearIsometryEquiv.neg ℝ (E := E4)).measurePreserving.map_eq

local instance : μ.IsNegInvariant := volume_neg_invariant

private theorem product_kernel_integrable (f g : E4 → ℝ) (hf : Continuous f)
    (hfc : HasCompactSupport f) (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable (productKernel f g) (μ.prod μ) := by
  have hCompact : IsCompact (tsupport f ∪ tsupport g) := IsCompact.union hfc hgc
  obtain ⟨R, hR⟩ := hCompact.isBounded.subset_ball (0 : E4)
  obtain ⟨Mf, hMf⟩ := hfc.exists_bound_of_continuous hf
  obtain ⟨Mg, hMg⟩ := hgc.exists_bound_of_continuous hg
  have hMf₀ : 0 ≤ Mf := (norm_nonneg (f 0)).trans (hMf 0)
  have hMg₀ : 0 ≤ Mg := (norm_nonneg (g 0)).trans (hMg 0)
  let X := Metric.ball (0 : E4) R
  let Y := Metric.ball (0 : E4) (2 * R)
  let F : E4 → ℝ := X.indicator (fun _ => Mf * Mg)
  let G : E4 → ℝ := Y.indicator (fun y => ‖potential y‖)
  have hF : Integrable F μ := (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
    (integrableOn_const (measure_ball_ne_top (μ := μ)))
  have hY : IntegrableOn potential Y μ :=
    newton_potential_local_integrability_and_test_limit.1 (2 * R)
  have hG : Integrable G μ :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr hY.norm
  have hMeas : Measurable (productKernel f g) :=
    ((potential_measurable.comp measurable_snd).mul
      (hf.measurable.comp (measurable_fst.sub measurable_snd))).mul
        (hg.measurable.comp measurable_fst)
  refine (hF.mul_prod hG).mono' hMeas.aestronglyMeasurable ?_
  filter_upwards with z
  rcases z with ⟨x, y⟩
  change ‖potential y * f (x - y) * g x‖ ≤ F x * G y
  have hFx : 0 ≤ F x := by
    by_cases hx : x ∈ X
    · simpa only [F, Set.indicator_of_mem hx] using mul_nonneg hMf₀ hMg₀
    · simp only [F, Set.indicator_of_notMem hx, le_refl]
  have hGy : 0 ≤ G y := by
    by_cases hy : y ∈ Y
    · simpa only [G, Set.indicator_of_mem hy] using norm_nonneg (potential y)
    · simp only [G, Set.indicator_of_notMem hy, le_refl]
  by_cases hf₀ : f (x - y) = 0
  · simpa only [hf₀, mul_zero, zero_mul, norm_zero] using mul_nonneg hFx hGy
  by_cases hg₀ : g x = 0
  · simpa only [hg₀, mul_zero, norm_zero] using mul_nonneg hFx hGy
  have hxs : x ∈ tsupport g := subset_tsupport g hg₀
  have hxys : x - y ∈ tsupport f := subset_tsupport f hf₀
  have hx : x ∈ X := hR (Or.inr hxs)
  have hxy : x - y ∈ X := hR (Or.inl hxys)
  have hy : y ∈ Y := by
    apply mem_ball_zero_iff.mpr
    calc
      ‖y‖ = ‖x - (x - y)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
      _ < 2 * R := by
        linarith [mem_ball_zero_iff.mp hx, mem_ball_zero_iff.mp hxy]
  have hFVal : F x = Mf * Mg := Set.indicator_of_mem hx _
  have hGVal : G y = ‖potential y‖ := Set.indicator_of_mem hy _
  rw [hFVal, hGVal, norm_mul, norm_mul]
  calc
    _ ≤ ‖potential y‖ * Mf * ‖g x‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMf _) (norm_nonneg _)) (norm_nonneg _)
    _ ≤ ‖potential y‖ * Mf * Mg :=
      mul_le_mul_of_nonneg_left (hMg _) (mul_nonneg (norm_nonneg _) hMf₀)
    _ = _ := by ring

run_cmd recordBoundary "ACTUAL_PRODUCT_INTEGRABILITY_WITH_TRUNCATED_NEWTON_KERNEL_END"

private theorem product_kernel_integrate_second (f g : E4 → ℝ) (x : E4) :
    (∫ y : E4, productKernel f g (x, y) ∂μ) = applyPotential f x * g x :=
  integral_mul_const (g x) (fun y : E4 => potential y * f (x - y))

private theorem pairing_integrable (f g : E4 → ℝ)
    (h : Integrable (productKernel f g) (μ.prod μ)) :
    Integrable (fun x : E4 => applyPotential f x * g x) μ :=
  h.integral_prod_left.congr (Eventually.of_forall (product_kernel_integrate_second f g))

private theorem pairing_swap_integrals (f g : E4 → ℝ)
    (h : Integrable (productKernel f g) (μ.prod μ)) :
    (∫ x : E4, applyPotential f x * g x ∂μ) =
      ∫ y : E4, ∫ x : E4, productKernel f g (x, y) ∂μ ∂μ := by
  calc
    _ = ∫ x : E4, ∫ y : E4, productKernel f g (x, y) ∂μ ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x => (product_kernel_integrate_second f g x).symm)
    _ = _ := integral_integral_swap (f := fun x y : E4 => productKernel f g (x, y)) h

private theorem shifted_pairing (f g : E4 → ℝ) (y : E4) :
    (∫ x : E4, productKernel f g (x, y) ∂μ) =
      potential y * ∫ z : E4, f z * g (z + y) ∂μ := by
  calc
    _ = ∫ z : E4, productKernel f g (z + y, y) ∂μ :=
      (integral_add_right_eq_self (μ := μ) (fun x : E4 => productKernel f g (x, y)) y).symm
    _ = ∫ z : E4, potential y * (f z * g (z + y)) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by simp [productKernel, mul_assoc]
    _ = _ := integral_const_mul (potential y) (fun z : E4 => f z * g (z + y))

private theorem reflected_shifted_pairing (f g : E4 → ℝ) (y : E4) :
    potential (-y) * (∫ z : E4, f z * g (z + -y) ∂μ) =
      ∫ x : E4, productKernel g f (x, y) ∂μ := by
  rw [potential_even, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [productKernel, sub_eq_add_neg]
    ring

run_cmd recordBoundary "ACTUAL_FUBINI_HAAR_TRANSLATION_AND_EVENNESS_END"


theorem original_newton_potential_symmetric_pairing :
  let μ : Measure E4 := volume;
  let Φ := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹;
  let U := fun (f : E4 → ℝ) (x : E4) => ∫ y : E4, Φ y * f (x - y) ∂μ;
  ∀ f g : E4 → ℝ, Continuous f → HasCompactSupport f → Continuous g → HasCompactSupport g →
    Integrable (fun x : E4 => U f x * g x) μ ∧
    Integrable (fun x : E4 => f x * U g x) μ ∧
    (∫ x : E4, U f x * g x ∂μ) = ∫ x : E4, f x * U g x ∂μ := by
  dsimp only
  intro f g hf hfc hg hgc
  have hFG := product_kernel_integrable f g hf hfc hg hgc
  have hGF := product_kernel_integrable g f hg hgc hf hfc
  change Integrable (fun x : E4 => applyPotential f x * g x) μ ∧
    Integrable (fun x : E4 => f x * applyPotential g x) μ ∧
    (∫ x : E4, applyPotential f x * g x ∂μ) = ∫ x : E4, f x * applyPotential g x ∂μ
  refine ⟨pairing_integrable f g hFG, ?_, ?_⟩
  · simpa only [mul_comm] using pairing_integrable g f hGF
  calc
    _ = ∫ y : E4, ∫ x : E4, productKernel f g (x, y) ∂μ ∂μ :=
      pairing_swap_integrals f g hFG
    _ = ∫ y : E4, potential y * ∫ z : E4, f z * g (z + y) ∂μ ∂μ :=
      integral_congr_ae (Eventually.of_forall (shifted_pairing f g))
    _ = ∫ y : E4, potential (-y) * ∫ z : E4, f z * g (z + -y) ∂μ ∂μ :=
      (integral_neg_eq_self (fun y : E4 => potential y * ∫ z : E4, f z * g (z + y) ∂μ) μ).symm
    _ = ∫ y : E4, ∫ x : E4, productKernel g f (x, y) ∂μ ∂μ :=
      integral_congr_ae (Eventually.of_forall (reflected_shifted_pairing f g))
    _ = ∫ x : E4, applyPotential g x * f x ∂μ :=
      (pairing_swap_integrals g f hGF).symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

run_cmd recordBoundary "ACTUAL_ORIGINAL_SYMMETRIC_NEWTON_PAIRING_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonPotentialPairing
