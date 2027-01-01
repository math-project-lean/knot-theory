import ColumnMap
import ColumnDiagonal

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 650000

open MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace InnerProductSpace

namespace Knot036.ShortIndex

variable {α H ι : Type*} [MeasurableSpace α]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def whole (μ : Measure α) (v : α → H) (hv : MemLp v 2 μ) : Lp ℝ 2 μ →L[ℝ] H :=
  columnMap (LinearIsometry.id : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ) v hv

private theorem coefficient_in_l2 (μ : Measure α) (v : α → H) (hv : MemLp v 2 μ) (y : H) :
    ∃ f : Lp ℝ 2 μ, ∀ᵐ p ∂μ, f p = ⟪v p, y⟫_ℝ := by
  have h : MemLp (fun p => ⟪v p, y⟫_ℝ) 2 μ := by
    simpa only [innerSL_apply_apply, real_inner_comm y] using
      hv.continuousLinearMap_comp (innerSL ℝ y)
  exact ⟨h.toLp _, h.coeFn_toLp⟩

theorem whole_adjoint (μ : Measure α) (v : α → H) (hv : MemLp v 2 μ) (y : H) :
    ∀ᵐ p ∂μ, (adjoint (whole μ v hv) y) p = ⟪v p, y⟫_ℝ :=
  columnMap_adjoint_ae (LinearIsometry.id : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ)
    v hv (coefficient_in_l2 μ v hv) y

theorem whole_mass (μ : Measure α) (v : α → H) (hv : MemLp v 2 μ)
    (e : HilbertBasis ι ℝ H) [Countable ι] :
    HasSum (fun i => ‖adjoint (whole μ v hv) (e i)‖ ^ 2) (∫ p, ‖v p‖ ^ 2 ∂μ) := by
  have hi := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  exact column_parseval μ e (adjoint (whole μ v hv)) v hv.aestronglyMeasurable hi
    (fun i => columnMap_adjoint_norm_sq (LinearIsometry.id : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ)
      v hv (coefficient_in_l2 μ v hv) (e i))

theorem whole_hs (μ : Measure α) (v : α → H) (hv : MemLp v 2 μ)
    (e : HilbertBasis ι ℝ H) [Countable ι] (c : ℝ) (hc : 0 ≤ c)
    (hb : (∫ p, ‖v p‖ ^ 2 ∂μ) ≤ c ^ 2) : HSBound e (adjoint (whole μ v hv)) c := by
  have h := whole_mass μ v hv e
  exact ⟨hc, h.summable, h.tsum_eq.trans_le hb⟩

#print axioms whole
#print axioms whole_adjoint
#print axioms whole_mass
#print axioms whole_hs

end Knot036.ShortIndex
end
