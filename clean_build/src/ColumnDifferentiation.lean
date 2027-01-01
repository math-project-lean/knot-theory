import ColumnMap
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section

open Filter MeasureTheory Set Topology

namespace Knot036.ShortIndex

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

variable {α H K : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

private theorem column_dom_integrable (h : H →ₗᵢ[ℝ] Lp ℝ 2 μ) (x : H) {g : α → ℝ}
    (hg : MemLp g 2 μ) : Integrable (fun p => ‖(h x) p‖ * ‖g p‖) μ := by
  simpa only [norm_smul] using (columnMap_integrable h hg x).norm

theorem columnMap_hasDerivAt (h : H →ₗᵢ[ℝ] Lp ℝ 2 μ)
    (V : ℝ → α → K) (T : ℝ → H →L[ℝ] K) {a b t : ℝ}
    (ht : t ∈ Ioo a b) (_hpos : Ioo a b ⊆ Ioi 0)
    (hV : ∀ s ∈ Ioo a b, MemLp (V s) 2 μ)
    (hT : ∀ s ∈ Ioo a b, ∀ x, T s x = ∫ p, (h x) p • V s p ∂μ)
    (W : ℝ → α → K)
    (hW : ∀ᵐ p ∂μ, ∀ s ∈ Ioo a b, HasDerivAt (fun r => V r p) (W s p) s)
    (g : α → ℝ) (hg : MemLp g 2 μ)
    (hbound : ∀ᵐ p ∂μ, ∀ s ∈ Ioo a b, ‖W s p‖ ≤ g p)
    (hWt : MemLp (W t) 2 μ) :
    ∀ x, HasDerivAt (fun s => T s x) (columnMap h (W t) hWt x) t := by
  intro x
  let F : ℝ → α → K := fun s p => (h x) p • V s p
  let G : ℝ → α → K := fun s p => (h x) p • W s p
  let B : α → ℝ := fun p => ‖(h x) p‖ * ‖g p‖
  have hnear : Ioo a b ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hFm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) μ := by
    filter_upwards [hnear] with s hs
    exact (columnMap_integrable h (hV s hs) x).aestronglyMeasurable
  have hFi : Integrable (F t) μ := columnMap_integrable h (hV t ht) x
  have hGm : AEStronglyMeasurable (G t) μ := (columnMap_integrable h hWt x).aestronglyMeasurable
  have hBi : Integrable B μ := column_dom_integrable h x hg
  have hGB : ∀ᵐ p ∂μ, ∀ s ∈ Ioo a b, ‖G s p‖ ≤ B p := by
    filter_upwards [hbound] with p hp
    intro s hs
    change ‖(h x) p • W s p‖ ≤ ‖(h x) p‖ * ‖g p‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((hp s hs).trans (by rw [Real.norm_eq_abs]; exact le_abs_self _)) (norm_nonneg _)
  have hG : ∀ᵐ p ∂μ, ∀ s ∈ Ioo a b, HasDerivAt (fun r => F r p) (G s p) s := by
    filter_upwards [hW] with p hp
    intro s hs
    exact HasDerivAt.fun_const_smul ((h x) p) (hp s hs)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := B) hnear hFm hFi hGm hGB hBi hG).2
  have heq : (fun s => T s x) =ᶠ[𝓝 t] (fun s => ∫ p, F s p ∂μ) := by
    filter_upwards [hnear] with s hs
    exact hT s hs x
  rw [columnMap_apply]
  exact hd.congr_of_eventuallyEq heq

theorem columnMap_continuousAt (h : H →ₗᵢ[ℝ] Lp ℝ 2 μ)
    (V : ℝ → α → K) (T : ℝ → H →L[ℝ] K) {a b t : ℝ}
    (ht : t ∈ Ioo a b) (_hpos : Ioo a b ⊆ Ioi 0)
    (hV : ∀ s ∈ Ioo a b, MemLp (V s) 2 μ)
    (hT : ∀ s ∈ Ioo a b, ∀ x, T s x = ∫ p, (h x) p • V s p ∂μ)
    (hc : ∀ᵐ p ∂μ, ContinuousAt (fun r => V r p) t)
    (g : α → ℝ) (hg : MemLp g 2 μ)
    (hbound : ∀ᵐ p ∂μ, ∀ s ∈ Ioo a b, ‖V s p‖ ≤ g p) :
    ∀ x, ContinuousAt (fun s => T s x) t := by
  intro x
  let F : ℝ → α → K := fun s p => (h x) p • V s p
  let B : α → ℝ := fun p => ‖(h x) p‖ * ‖g p‖
  have hnear : Ioo a b ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hFm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) μ := by
    filter_upwards [hnear] with s hs
    exact (columnMap_integrable h (hV s hs) x).aestronglyMeasurable
  have hFB : ∀ᶠ s in 𝓝 t, ∀ᵐ p ∂μ, ‖F s p‖ ≤ B p := by
    filter_upwards [hnear] with s hs
    filter_upwards [hbound] with p hp
    change ‖(h x) p • V s p‖ ≤ ‖(h x) p‖ * ‖g p‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((hp s hs).trans (by rw [Real.norm_eq_abs]; exact le_abs_self _)) (norm_nonneg _)
  have hlim : ∀ᵐ p ∂μ, Tendsto (fun s => F s p) (𝓝 t) (𝓝 (F t p)) := by
    filter_upwards [hc] with p hp
    exact ((continuousAt_const : ContinuousAt (fun _ : ℝ => (h x) p) t).smul hp).tendsto
  have hd := tendsto_integral_filter_of_dominated_convergence B hFm hFB
    (column_dom_integrable h x hg) hlim
  have heq : (fun s => T s x) =ᶠ[𝓝 t] (fun s => ∫ p, F s p ∂μ) := by
    filter_upwards [hnear] with s hs
    exact hT s hs x
  change Tendsto (fun s => T s x) (𝓝 t) (𝓝 (T t x))
  rw [hT t ht x]
  exact hd.congr' heq.symm

#print axioms columnMap_hasDerivAt
#print axioms columnMap_continuousAt

end Knot036.ShortIndex
end
