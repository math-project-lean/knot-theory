import ColumnParseval
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace InnerProductSpace

namespace Knot036.ShortIndex

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1200000

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private theorem l2_norm_sq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Lp E 2 μ) : ‖f‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 ∂μ := by
  calc
    ‖f‖ ^ 2 = ⟪f, f⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ∫ p, ⟪f p, f p⟫_ℝ ∂μ := L2.inner_def f f
    _ = _ := integral_congr_ae (ae_of_all μ fun p => real_inner_self_eq_norm_sq (f p))

private theorem l2_mul_bounds {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun p => f p * g p) μ ∧
      (∫ p, f p * g p ∂μ) ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  have hrep : (fun p => ⟪(hf.toLp f) p, (hg.toLp g) p⟫_ℝ) =ᵐ[μ] fun p => f p * g p := by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with p hp hq
    rw [Real.inner_apply, hp, hq]
  have hi : Integrable (fun p => ⟪(hf.toLp f) p, (hg.toLp g) p⟫_ℝ) μ :=
    L2.integrable_inner (hf.toLp f) (hg.toLp g)
  refine ⟨hi.congr hrep, ?_⟩
  rw [← integral_congr_ae hrep, ← L2.inner_def]
  exact real_inner_le_norm _ _

section Construction

variable {H K : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]

theorem columnMap_integrable (h : H →ₗᵢ[ℝ] Lp ℝ 2 μ) {v : α → K}
    (hv : MemLp v 2 μ) (x : H) : Integrable (fun p => (h x) p • v p) μ := by
  have hx := Lp.memLp (h x)
  refine (l2_mul_bounds hx.norm hv.norm).1.mono'
    (hx.aestronglyMeasurable.smul hv.aestronglyMeasurable) (ae_of_all μ fun p => ?_)
  rw [norm_smul]

private theorem column_integral_bound (h : H →ₗᵢ[ℝ] Lp ℝ 2 μ) {v : α → K}
    (hv : MemLp v 2 μ) (x : H) :
    ‖∫ p, (h x) p • v p ∂μ‖ ≤ Real.sqrt (∫ p, ‖v p‖ ^ 2 ∂μ) * ‖x‖ := by
  have hx := Lp.memLp (h x)
  let f : α → ℝ := fun p => ‖(h x) p‖
  let g : α → ℝ := fun p => ‖v p‖
  have hf : MemLp f 2 μ := hx.norm
  have hg : MemLp g 2 μ := hv.norm
  have hfn : ‖hf.toLp f‖ = ‖x‖ := by
    calc
      ‖hf.toLp f‖ = (eLpNorm f 2 μ).toReal := Lp.norm_toLp f hf
      _ = (eLpNorm (h x) 2 μ).toReal := by
        rw [show eLpNorm f 2 μ = eLpNorm (h x) 2 μ from
          eLpNorm_norm _ hx.aestronglyMeasurable]
      _ = ‖h x‖ := (Lp.norm_def (h x)).symm
      _ = ‖x‖ := h.norm_map x
  have hgn : ‖hg.toLp g‖ = Real.sqrt (∫ p, ‖v p‖ ^ 2 ∂μ) := by
    have hs : ‖hg.toLp g‖ ^ 2 = ∫ p, ‖v p‖ ^ 2 ∂μ := by
      rw [l2_norm_sq_integral]
      apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp] with p hp
      rw [hp]
      exact congrArg (fun r : ℝ => r ^ 2) (Real.norm_of_nonneg (norm_nonneg (v p)))
    rw [← hs, Real.sqrt_sq (norm_nonneg _)]
  calc
    _ ≤ ∫ p, ‖(h x) p • v p‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ p, f p * g p ∂μ := integral_congr_ae (ae_of_all μ fun p => norm_smul ((h x) p) (v p))
    _ ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := (l2_mul_bounds hf hg).2
    _ = _ := by rw [hfn, hgn, mul_comm]

private def columnLinear (h : H →ₗᵢ[ℝ] Lp ℝ 2 μ) {v : α → K} (hv : MemLp v 2 μ) :
    H →ₗ[ℝ] K where
  toFun x := ∫ p, (h x) p • v p ∂μ
  map_add' x y := by
    change (∫ p, (h (x + y)) p • v p ∂μ) =
      (∫ p, (h x) p • v p ∂μ) + ∫ p, (h y) p • v p ∂μ
    rw [h.map_add]
    calc
      _ = ∫ p, (h x) p • v p + (h y) p • v p ∂μ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add (h x) (h y)] with p hp
        change (h x + h y) p = (h x) p + (h y) p at hp
        rw [hp, add_smul]
      _ = _ := integral_add (columnMap_integrable h hv x) (columnMap_integrable h hv y)
  map_smul' c x := by
    change (∫ p, (h (c • x)) p • v p ∂μ) = c • ∫ p, (h x) p • v p ∂μ
    rw [h.map_smul]
    calc
      _ = ∫ p, c • ((h x) p • v p) ∂μ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c (h x)] with p hp
        change (c • h x) p = c • (h x) p at hp
        rw [hp, smul_assoc]
      _ = _ := integral_smul c (fun p => (h x) p • v p)

def columnMap (h : H →ₗᵢ[ℝ] Lp ℝ 2 μ) (v : α → K) (hv : MemLp v 2 μ) : H →L[ℝ] K :=
  (columnLinear h hv).mkContinuous (Real.sqrt (∫ p, ‖v p‖ ^ 2 ∂μ)) (column_integral_bound h hv)

theorem columnMap_apply (h : H →ₗᵢ[ℝ] Lp ℝ 2 μ) (v : α → K) (hv : MemLp v 2 μ)
    (x : H) : columnMap h v hv x = ∫ p, (h x) p • v p ∂μ := rfl

theorem columnMap_opNorm (h : H →ₗᵢ[ℝ] Lp ℝ 2 μ) (v : α → K) (hv : MemLp v 2 μ) :
    ‖columnMap h v hv‖ ≤ Real.sqrt (∫ p, ‖v p‖ ^ 2 ∂μ) := by
  refine (columnMap h v hv).opNorm_le_bound (Real.sqrt_nonneg _) (fun x => ?_)
  rw [columnMap_apply]
  exact column_integral_bound h hv x

theorem columnMap_comp {K' : Type*} [NormedAddCommGroup K'] [NormedSpace ℝ K'] [CompleteSpace K']
    (h : H →ₗᵢ[ℝ] Lp ℝ 2 μ) (v : α → K) (hv : MemLp v 2 μ) (g : K →L[ℝ] K') :
    g.comp (columnMap h v hv) =
      columnMap h (fun p => g (v p)) (hv.continuousLinearMap_comp g) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.comp_apply, columnMap_apply]
  calc
    _ = ∫ p, g ((h x) p • v p) ∂μ :=
      (g.integral_comp_comm (columnMap_integrable h hv x)).symm
    _ = _ := integral_congr_ae (ae_of_all μ fun p => map_smul g ((h x) p) (v p))

end Construction

section Adjoint

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

theorem columnMap_inner (h : H →ₗᵢ[ℝ] Lp ℝ 2 μ) (v : α → K) (hv : MemLp v 2 μ)
    (x : H) (y : K) :
    ⟪columnMap h v hv x, y⟫_ℝ = ∫ p, (h x) p * ⟪v p, y⟫_ℝ ∂μ := by
  rw [real_inner_comm y (columnMap h v hv x), columnMap_apply,
    ← integral_inner (columnMap_integrable h hv x) y]
  apply integral_congr_ae
  exact ae_of_all μ fun p => by dsimp only; rw [real_inner_smul_right, real_inner_comm (v p) y]

theorem columnMap_adjoint_ae (h : H →ₗᵢ[ℝ] Lp ℝ 2 μ) (v : α → K) (hv : MemLp v 2 μ)
    (hread : ∀ y : K, ∃ x : H, ∀ᵐ p ∂μ, (h x) p = ⟪v p, y⟫_ℝ) (y : K) :
    ∀ᵐ p ∂μ, (h ((columnMap h v hv).adjoint y)) p = ⟪v p, y⟫_ℝ := by
  obtain ⟨x, hx⟩ := hread y
  have he : (columnMap h v hv).adjoint y = x := by
    apply ext_inner_left ℝ
    intro z
    calc
      _ = ⟪columnMap h v hv z, y⟫_ℝ := adjoint_inner_right _ _ _
      _ = ∫ p, (h z) p * ⟪v p, y⟫_ℝ ∂μ := columnMap_inner h v hv z y
      _ = ∫ p, ⟪(h z) p, (h x) p⟫_ℝ ∂μ := by
        apply integral_congr_ae
        filter_upwards [hx] with p hp
        rw [Real.inner_apply, hp]
      _ = ⟪h z, h x⟫_ℝ := (L2.inner_def (h z) (h x)).symm
      _ = _ := h.inner_map_map z x
  rw [he]
  exact hx

theorem columnMap_adjoint_norm_sq (h : H →ₗᵢ[ℝ] Lp ℝ 2 μ) (v : α → K) (hv : MemLp v 2 μ)
    (hread : ∀ y : K, ∃ x : H, ∀ᵐ p ∂μ, (h x) p = ⟪v p, y⟫_ℝ) (y : K) :
    ‖(columnMap h v hv).adjoint y‖ ^ 2 = ∫ p, ⟪v p, y⟫_ℝ ^ 2 ∂μ := by
  let x := (columnMap h v hv).adjoint y
  change ‖x‖ ^ 2 = _
  calc
    ‖x‖ ^ 2 = ‖h x‖ ^ 2 := by rw [h.norm_map]
    _ = ∫ p, ‖(h x) p‖ ^ 2 ∂μ := l2_norm_sq_integral (h x)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [columnMap_adjoint_ae h v hv hread y] with p hp
      change (h x) p = _ at hp
      rw [hp, Real.norm_eq_abs, sq_abs]

theorem columnMap_adjoint_hs {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ K)
    (h : H →ₗᵢ[ℝ] Lp ℝ 2 μ) (v : α → K) (hv : MemLp v 2 μ)
    (hread : ∀ y : K, ∃ x : H, ∀ᵐ p ∂μ, (h x) p = ⟪v p, y⟫_ℝ) :
    HSBound e (columnMap h v hv).adjoint (Real.sqrt (∫ p, ‖v p‖ ^ 2 ∂μ)) := by
  have hi := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hnonneg : 0 ≤ (∫ p, ‖v p‖ ^ 2 ∂μ) := integral_nonneg fun p => sq_nonneg _
  exact hs_of_columns μ e (columnMap h v hv).adjoint v hv.aestronglyMeasurable hi
    (fun j => columnMap_adjoint_norm_sq h v hv hread (e j)) _ (Real.sqrt_nonneg _)
    (Real.sq_sqrt hnonneg).symm.le

end Adjoint

#print axioms columnMap_integrable
#print axioms columnMap
#print axioms columnMap_apply
#print axioms columnMap_opNorm
#print axioms columnMap_comp
#print axioms columnMap_inner
#print axioms columnMap_adjoint_ae
#print axioms columnMap_adjoint_norm_sq
#print axioms columnMap_adjoint_hs

end Knot036.ShortIndex
end
