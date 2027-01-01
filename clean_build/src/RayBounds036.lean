import DeckTrace036

noncomputable section

open Set
open Filter
open Topology
open scoped ContDiff

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private theorem ray_in_cthickening {K : Set Plane} {δ : ℝ} (y n : Plane) (t r : ℝ)
    (hSmall : t * ‖n‖ < δ) (hEnd : ray036 y n t ∈ K) (hr : r ∈ Icc 0 t) :
    ray036 y n r ∈ Metric.cthickening δ K := by
  refine Metric.mem_cthickening_of_dist_le (ray036 y n r) (ray036 y n t) δ K hEnd ?_
  have he : ray036 y n r - ray036 y n t = (r - t) • n := by
    simp only [ray036, sub_smul]
    abel
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hr.2), neg_sub]
  exact (mul_le_mul_of_nonneg_right (sub_le_self t hr.1) (norm_nonneg n)).trans hSmall.le

private theorem ray_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Plane → E) (y n : Plane) (r : ℝ) (hF : DifferentiableAt ℝ F (ray036 y n r)) :
    HasDerivAt (fun t : ℝ => F (ray036 y n t)) (fderiv ℝ F (ray036 y n r) n) r := by
  have hRay : HasDerivAt (ray036 y n) n r := ray036_deriv y n r
  exact hF.hasFDerivAt.comp_hasDerivAt r hRay

private theorem compact_pair_bound {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {L : Set Plane} (hL : IsCompact L) (a : Plane → E) (b : Plane → F)
    (ha : ContinuousOn a L) (hb : ContinuousOn b L) :
    ∃ B : ℝ, 0 < B ∧ (∀ z ∈ L, ‖a z‖ ≤ B) ∧ (∀ z ∈ L, ‖b z‖ ≤ B) := by
  obtain ⟨A, hA⟩ := hL.exists_bound_of_continuousOn ha
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn hb
  exact ⟨max 1 (max A C), zero_lt_one.trans_le (le_max_left _ _),
    fun z hz => (hA z hz).trans ((le_max_left A C).trans (le_max_right _ _)),
    fun z hz => (hC z hz).trans ((le_max_right A C).trans (le_max_right _ _))⟩

private theorem abs_two_slots (D : Plane →L[ℝ] Plane →L[ℝ] ℝ) (n s : Plane) :
    |D n s| ≤ ‖D‖ * ‖n‖ * ‖s‖ := by
  rw [← Real.norm_eq_abs]
  exact ((D n).le_opNorm s).trans (mul_le_mul_of_nonneg_right (D.le_opNorm n) (norm_nonneg s))

theorem ray_taylor_bound (f : Plane → ℝ) (K W : Set Plane) (hK : IsCompact K)
    (hW : IsOpen W) (hKW : K ⊆ W) (hf : ContDiffOn ℝ ∞ f W) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℝ, 0 < B ∧
      ∀ (y n : Plane) (t : ℝ), 0 < t → t * ‖n‖ < δ → ray036 y n t ∈ K →
        y ∈ W ∧ |f (ray036 y n t) - f y - t * fderiv ℝ f y n| ≤ B * ‖n‖ ^ 2 * t ^ 2 ∧
          |fderiv ℝ f y n| ≤ B * ‖n‖ := by
  obtain ⟨δ, hδ, hLW⟩ := hK.exists_cthickening_subset_open hW hKW
  let L := Metric.cthickening δ K
  have hL : IsCompact L := hK.cthickening
  have hDf : ContDiffOn ℝ ∞ (fderiv ℝ f) W := hf.fderiv_of_isOpen hW (by simp)
  have hDDf : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ f)) W := hDf.fderiv_of_isOpen hW (by simp)
  obtain ⟨B, hB, hFirst, hSecond⟩ := compact_pair_bound hL (fderiv ℝ f)
    (fderiv ℝ (fderiv ℝ f)) (hDf.continuousOn.mono hLW) (hDDf.continuousOn.mono hLW)
  refine ⟨δ, hδ, B, hB, ?_⟩
  intro y n t ht hSmall hEnd
  have hRay (r : ℝ) (hr : r ∈ Icc 0 t) : ray036 y n r ∈ L :=
    ray_in_cthickening y n t r hSmall hEnd hr
  have hZero : ray036 y n 0 = y := by simp [ray036]
  have hy : y ∈ L := by
    simpa only [hZero] using hRay 0 ⟨le_rfl, ht.le⟩
  let F : ℝ → ℝ := fun r => f (ray036 y n r)
  let G : ℝ → ℝ := fun r => fderiv ℝ f (ray036 y n r) n
  have hF (r : ℝ) (hr : r ∈ Icc 0 t) : HasDerivAt F (G r) r :=
    ray_derivative f y n r
      ((hf.contDiffAt (hW.mem_nhds (hLW (hRay r hr)))).differentiableAt (by simp))
  have hG (r : ℝ) (hr : r ∈ Icc 0 t) :
      ∃ d, HasDerivAt G d r ∧ |d| ≤ B * ‖n‖ ^ 2 := by
    let D := fderiv ℝ (fderiv ℝ f) (ray036 y n r)
    have hd : DifferentiableAt ℝ (fderiv ℝ f) (ray036 y n r) :=
      (hDf.contDiffAt (hW.mem_nhds (hLW (hRay r hr)))).differentiableAt (by simp)
    refine ⟨D n n, (ContinuousLinearMap.apply ℝ ℝ n).hasFDerivAt.comp_hasDerivAt r
      (ray_derivative (fderiv ℝ f) y n r hd), ?_⟩
    calc
      _ ≤ ‖D‖ * ‖n‖ * ‖n‖ := abs_two_slots D n n
      _ = ‖D‖ * ‖n‖ ^ 2 := by ring
      _ ≤ B * ‖n‖ ^ 2 := mul_le_mul_of_nonneg_right (hSecond _ (hRay r hr)) (sq_nonneg ‖n‖)
  refine ⟨hLW hy, ?_, ?_⟩
  · simpa only [F, G, hZero] using second_bound036 F G t (B * ‖n‖ ^ 2) ht hF hG
  · rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f y).le_opNorm n).trans
      (mul_le_mul_of_nonneg_right (hFirst y hy) (norm_nonneg n))

theorem ray_form_bound (g : Plane → Plane →L[ℝ] ℝ) (K W : Set Plane) (hK : IsCompact K)
    (hW : IsOpen W) (hKW : K ⊆ W) (hg : ContDiffOn ℝ ∞ g W) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℝ, 0 < B ∧
      ∀ (y n : Plane) (t : ℝ), 0 < t → t * ‖n‖ < δ → ray036 y n t ∈ K →
        y ∈ W ∧ ∀ s : Plane,
          |g (ray036 y n t) s - g y s| ≤ B * ‖n‖ * ‖s‖ * t ∧ |g y s| ≤ B * ‖s‖ := by
  obtain ⟨δ, hδ, hLW⟩ := hK.exists_cthickening_subset_open hW hKW
  let L := Metric.cthickening δ K
  have hL : IsCompact L := hK.cthickening
  have hDg : ContDiffOn ℝ ∞ (fderiv ℝ g) W := hg.fderiv_of_isOpen hW (by simp)
  obtain ⟨B, hB, hValue, hDeriv⟩ := compact_pair_bound hL g (fderiv ℝ g)
    (hg.continuousOn.mono hLW) (hDg.continuousOn.mono hLW)
  refine ⟨δ, hδ, B, hB, ?_⟩
  intro y n t ht hSmall hEnd
  have hRay (r : ℝ) (hr : r ∈ Icc 0 t) : ray036 y n r ∈ L :=
    ray_in_cthickening y n t r hSmall hEnd hr
  have hZero : ray036 y n 0 = y := by simp [ray036]
  have hStart : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.le⟩
  have hLast : t ∈ Icc 0 t := ⟨ht.le, le_rfl⟩
  have hy : y ∈ L := by simpa only [hZero] using hRay 0 hStart
  refine ⟨hLW hy, fun s => ⟨?_, ?_⟩⟩
  · let G : ℝ → ℝ := fun r => g (ray036 y n r) s
    have hG (r : ℝ) (hr : r ∈ Icc 0 t) :
        HasDerivAt G (fderiv ℝ g (ray036 y n r) n s) r :=
      (ContinuousLinearMap.apply ℝ ℝ s).hasFDerivAt.comp_hasDerivAt r
        (ray_derivative g y n r
          ((hg.contDiffAt (hW.mem_nhds (hLW (hRay r hr)))).differentiableAt (by simp)))
    have hBound (r : ℝ) (hr : r ∈ Icc 0 t) : ‖deriv G r‖ ≤ B * ‖n‖ * ‖s‖ := by
      rw [(hG r hr).deriv, Real.norm_eq_abs]
      exact (abs_two_slots (fderiv ℝ g (ray036 y n r)) n s).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hDeriv _ (hRay r hr)) (norm_nonneg n)) (norm_nonneg s))
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun r hr => (hG r hr).differentiableAt) hBound (convex_Icc (0 : ℝ) t) hStart hLast
    simpa only [G, hZero, Real.norm_eq_abs, sub_zero, abs_of_pos ht] using h
  · rw [← Real.norm_eq_abs]
    exact ((g y).le_opNorm s).trans (mul_le_mul_of_nonneg_right (hValue y hy) (norm_nonneg s))

#print axioms Knot036.Chart.ray_taylor_bound
#print axioms Knot036.Chart.ray_form_bound

end Knot036.Chart
