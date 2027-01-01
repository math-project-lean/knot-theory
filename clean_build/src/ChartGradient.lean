import CutGradient
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section

open Filter Set
open scoped Topology

namespace Knot036.Excision

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option Elab.async false

open private tangent_sq gradient_le_of_large from CutGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem chart_bump [FiniteDimensional ℝ E]
    (U K : Set E) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ b : E → ℝ, ContDiff ℝ 2 b ∧ HasCompactSupport b ∧ tsupport b ⊆ U ∧
      (∀ x, 0 ≤ b x) ∧ ∀ x ∈ K, b =ᶠ[𝓝 x] (fun _ => 1) := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨b, hb, hRange, hSupport, hOne⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := 2) (s := Metric.thickening δ K) (t := Metric.cthickening (δ / 2) K)
    Metric.isOpen_thickening Metric.isClosed_cthickening
    (Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) K)
  have hSupp : tsupport b ⊆ Metric.cthickening δ K := by
    change closure (Function.support b) ⊆ Metric.cthickening δ K
    rw [hSupport]
    exact Metric.closure_thickening_subset_cthickening δ K
  have hC : IsCompact (Metric.cthickening δ K) := hK.cthickening
  refine ⟨b, hb, hC.of_isClosed_subset (isClosed_tsupport b) hSupp, hSupp.trans hδU,
    fun x => (hRange (mem_range_self x)).1, ?_⟩
  intro x hx
  have hx' : x ∈ Metric.thickening (δ / 2) K := Metric.self_subset_thickening (half_pos hδ) K hx
  exact Filter.eventually_of_mem (Metric.isOpen_thickening.mem_nhds hx') (fun z hz =>
    (hOne z).mp (Metric.thickening_subset_cthickening (δ / 2) K hz))

private theorem chart_cutoff_extension
    (U : Set E) (hU : IsOpen U) (b f : E → ℝ)
    (hb : ContDiff ℝ 2 b) (hc : HasCompactSupport b) (hs : tsupport b ⊆ U)
    (hb0 : ∀ x, 0 ≤ b x) (hf : ContDiffOn ℝ 2 f U) (hf0 : ∀ x ∈ U, 0 ≤ f x) :
    ContDiff ℝ 2 (b * f) ∧ HasCompactSupport (b * f) ∧ ∀ x, 0 ≤ (b * f) x := by
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x => ?_), hc.mul_right, fun x => ?_⟩
  · by_cases hx : x ∈ U
    · exact hb.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))
    · have hxs : x ∉ tsupport b := fun ht => hx (hs ht)
      have he : b * f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
        Filter.eventually_of_mem ((isClosed_tsupport b).isOpen_compl.mem_nhds hxs) (fun z hz => by
          change b z * f z = 0
          rw [image_eq_zero_of_notMem_tsupport hz, zero_mul])
      exact contDiffAt_const.congr_of_eventuallyEq he
  · change 0 ≤ b x * f x
    by_cases hx : x ∈ U
    · exact mul_nonneg (hb0 x) (hf0 x hx)
    · rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht)), zero_mul]

private theorem second_fderiv_bounded
    (F : E → ℝ) (hF : ContDiff ℝ 2 F) (hSupport : HasCompactSupport F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M := by
  have hD : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hCont : Continuous (fderiv ℝ (fderiv ℝ F)) := hD.continuous_fderiv (by norm_num)
  have hK : IsCompact (tsupport (fderiv ℝ (fderiv ℝ F))) := (hSupport.fderiv ℝ).fderiv ℝ
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ F)) hCont.continuousOn
  refine ⟨max 0 M, le_max_left _ _, fun z => ?_⟩
  by_cases hz : z ∈ tsupport (fderiv ℝ (fderiv ℝ F))
  · exact (hM z hz).trans (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport hz]
    exact (show ‖(0 : E →L[ℝ] E →L[ℝ] ℝ)‖ = 0 from @norm_zero (E →L[ℝ] E →L[ℝ] ℝ) _).le.trans (le_max_left _ _)

private theorem affine_line_contDiff (x v : E) : ContDiff ℝ 2 (fun t : ℝ => x + t • v) :=
  (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ => x)).add
    ((contDiff_id : ContDiff ℝ 2 (fun t : ℝ => t)).smul
      (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ => v)))

private theorem affine_line_deriv
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : E → Y) (x v : E) (t : ℝ) (h : DifferentiableAt ℝ F (x + t • v)) :
    HasDerivAt (fun s : ℝ => F (x + s • v)) (fderiv ℝ F (x + t • v) v) t := by
  have hLine : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  exact h.hasFDerivAt.comp_hasDerivAt t hLine

private theorem fderiv_sq_le_of_nonneg
    (F : E → ℝ) (hF : ContDiff ℝ 2 F) (hF0 : ∀ x, 0 ≤ F x)
    (M : ℝ) (hM : 0 ≤ M) (hBound : ∀ z, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M)
    (x v : E) :
    (fderiv ℝ F x v) ^ 2 ≤ 2 * (M * ‖v‖ ^ 2) * F x := by
  let φ (t : ℝ) := F (x + t • v)
  have hφ : ContDiff ℝ 2 φ := hF.comp (affine_line_contDiff x v)
  have hd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hD : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hd' : Differentiable ℝ (fderiv ℝ F) := hD.differentiable (by norm_num)
  have hFirst : deriv φ = (fun t => fderiv ℝ F (x + t • v) v) :=
    funext fun t => (affine_line_deriv F x v t (hd (x + t • v))).deriv
  have hSecond (t : ℝ) :
      deriv (deriv φ) t = fderiv ℝ (fderiv ℝ F) (x + t • v) v v := by
    rw [hFirst]
    have hLine := affine_line_deriv (fderiv ℝ F) x v t (hd' (x + t • v))
    simpa only [map_zero, add_zero] using (hLine.clm_apply (hasDerivAt_const t v)).deriv
  have hφBound (t : ℝ) : |deriv (deriv φ) t| ≤ M * ‖v‖ ^ 2 := by
    let A := fderiv ℝ (fderiv ℝ F) (x + t • v)
    rw [hSecond t, ← Real.norm_eq_abs]
    calc
      ‖A v v‖ ≤ ‖A v‖ * ‖v‖ := (A v).le_opNorm v
      _ ≤ (‖A‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (A.le_opNorm v) (norm_nonneg _)
      _ ≤ (M * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hBound (x + t • v)) (norm_nonneg _)) (norm_nonneg _)
      _ = M * ‖v‖ ^ 2 := by ring
  have h := deriv_sq_le_of_nonneg φ hφ (fun t => hF0 (x + t • v)) (M * ‖v‖ ^ 2)
    (mul_nonneg hM (sq_nonneg _)) hφBound 0
  simpa only [hFirst, φ, zero_smul, add_zero] using h

private theorem chart_unit_tangent
    (U : Set E) (hU : IsOpen U) (f g : E → ℝ)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U)
    (hUnit : ∀ x ∈ U, f x ^ 2 + g x ^ 2 = 1) (x : E) (hx : x ∈ U) (v : E) :
    f x * fderiv ℝ f x v + g x * fderiv ℝ g x v = 0 := by
  have hfd : DifferentiableAt ℝ f x := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hgd : DifferentiableAt ℝ g x := (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hF : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
    simpa only [zero_smul, add_zero] using affine_line_deriv f x v 0 (by
      simpa only [zero_smul, add_zero] using hfd)
  have hG : HasDerivAt (fun t : ℝ => g (x + t • v)) (fderiv ℝ g x v) 0 := by
    simpa only [zero_smul, add_zero] using affine_line_deriv g x v 0 (by
      simpa only [zero_smul, add_zero] using hgd)
  have hD : HasDerivAt (fun t : ℝ => f (x + t • v) ^ 2 + g (x + t • v) ^ 2)
      (2 * f x * fderiv ℝ f x v + 2 * g x * fderiv ℝ g x v) 0 := by
    simpa using (hF.fun_pow 2).fun_add (hG.fun_pow 2)
  have hLine : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    have hCont : ContinuousAt (fun t : ℝ => x + t • v) 0 :=
      (affine_line_contDiff x v).continuous.continuousAt
    simpa only [zero_smul, add_zero] using hCont.tendsto
  have he : (fun t : ℝ => f (x + t • v) ^ 2 + g (x + t • v) ^ 2) =ᶠ[𝓝 0] (fun _ => 1) :=
    Filter.eventually_of_mem (hLine (hU.mem_nhds hx)) (fun t ht => hUnit (x + t • v) ht)
  have hZero := he.deriv_eq
  rw [deriv_const, hD.deriv] at hZero
  linarith only [hZero]

theorem chart_cutoff_gradient_bound [FiniteDimensional ℝ E]
    (U K : Set E) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (f g : E → ℝ)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U)
    (hf0 : ∀ x ∈ U, 0 ≤ f x) (hg0 : ∀ x ∈ U, 0 ≤ g x)
    (hUnit : ∀ x ∈ U, f x ^ 2 + g x ^ 2 = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ v : E,
      (fderiv ℝ f x v) ^ 2 + (fderiv ℝ g x v) ^ 2 ≤ C * f x * g x * ‖v‖ ^ 2 := by
  obtain ⟨b, hb, hbC, hbU, hb0, hbNear⟩ := chart_bump U K hU hK hKU
  obtain ⟨hF, hFC, hF0⟩ := chart_cutoff_extension U hU b f hb hbC hbU hb0 hf hf0
  obtain ⟨hG, hGC, hG0⟩ := chart_cutoff_extension U hU b g hb hbC hbU hb0 hg hg0
  obtain ⟨MF, hMF, hF2⟩ := second_fderiv_bounded (b * f) hF hFC
  obtain ⟨MG, _, hG2⟩ := second_fderiv_bounded (b * g) hG hGC
  let M := max MF MG
  have hM : 0 ≤ M := hMF.trans (le_max_left _ _)
  refine ⟨8 * M, mul_nonneg (by norm_num) hM, fun x hx v => ?_⟩
  have hxU := hKU hx
  have hFE : b * f =ᶠ[𝓝 x] f := (hbNear x hx).mono (fun z hz => by
    change b z * f z = f z
    rw [hz, one_mul])
  have hGE : b * g =ᶠ[𝓝 x] g := (hbNear x hx).mono (fun z hz => by
    change b z * g z = g z
    rw [hz, one_mul])
  have hFd : fderiv ℝ (b * f) x = fderiv ℝ f x := hFE.fderiv_eq
  have hGd : fderiv ℝ (b * g) x = fderiv ℝ g x := hGE.fderiv_eq
  have hfB : (fderiv ℝ f x v) ^ 2 ≤ 2 * (M * ‖v‖ ^ 2) * f x := by
    have h := fderiv_sq_le_of_nonneg (b * f) hF hF0 M hM
      (fun z => (hF2 z).trans (le_max_left _ _)) x v
    rwa [hFd, hFE.self_of_nhds] at h
  have hgB : (fderiv ℝ g x v) ^ 2 ≤ 2 * (M * ‖v‖ ^ 2) * g x := by
    have h := fderiv_sq_le_of_nonneg (b * g) hG hG0 M hM
      (fun z => (hG2 z).trans (le_max_right _ _)) x v
    rwa [hGd, hGE.self_of_nhds] at h
  have hU1 := hUnit x hxU
  have hTan := chart_unit_tangent U hU f g hf hg hUnit x hxU v
  let S := (fderiv ℝ f x v) ^ 2 + (fderiv ℝ g x v) ^ 2
  have hS : 0 ≤ S := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hf1 : f x ≤ 1 := le_of_sq_le_sq (by
    rw [one_pow]
    linarith only [hU1, sq_nonneg (g x)]) zero_le_one
  have hg1 : g x ≤ 1 := le_of_sq_le_sq (by
    rw [one_pow]
    linarith only [hU1, sq_nonneg (f x)]) zero_le_one
  obtain ⟨hgS, hfS⟩ := tangent_sq (f x) (g x) (fderiv ℝ f x v) (fderiv ℝ g x v) hU1 hTan
  have hMV : 0 ≤ M * ‖v‖ ^ 2 := mul_nonneg hM (sq_nonneg _)
  by_cases hLarge : (1 / 2 : ℝ) ≤ g x ^ 2
  · calc
      S ≤ 8 * (M * ‖v‖ ^ 2) * f x * g x :=
        gradient_le_of_large (f x) (g x) S (M * ‖v‖ ^ 2)
          (hf0 x hxU) (hg0 x hxU) hg1 hS hMV hLarge (hgS.trans_le hfB)
      _ = 8 * M * f x * g x * ‖v‖ ^ 2 := by ring
  · have hOther : (1 / 2 : ℝ) ≤ f x ^ 2 := by
      linarith only [hU1, lt_of_not_ge hLarge]
    calc
      S ≤ 8 * (M * ‖v‖ ^ 2) * g x * f x :=
        gradient_le_of_large (g x) (f x) S (M * ‖v‖ ^ 2)
          (hg0 x hxU) (hf0 x hxU) hf1 hS hMV hOther (hfS.trans_le hgB)
      _ = 8 * M * f x * g x * ‖v‖ ^ 2 := by ring

#print axioms chart_cutoff_gradient_bound

end Knot036.Excision
end
