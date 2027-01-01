import FrameEstimates
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1280000
set_option maxRecDepth 6144
set_option linter.unusedSectionVars false
open Filter Topology
open scoped RealInnerProductSpace BigOperators InnerProductSpace
namespace Knot036.ShortIndex
open ContinuousLinearMap

variable {ι κ H K M : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]

open Set
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  {I : Type*} {l : Filter I} {t : I → ℝ} {T M : ℝ}


open MeasureTheory
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]


variable (μ : Measure α) {j : H →ₗᵢ[ℝ] Lp ℝ 2 μ} (P : OuterPath j)

structure ChartColumns (T : ℝ) where
  v : ℝ → α → H
  L : ℝ → α → H
  R : ℝ → α → H
  d : ℝ → α → ℝ
  g : α → ℝ
  ig : Integrable g μ
  mem : ∀ s ∈ Ioc 0 T, MemLp (v s) 2 μ
  eq : ∀ s, ∀ h : s ∈ Ioc 0 T, P.V s = whole μ (v s) (mem s h)
  integrable : ∀ t ∈ Ioc 0 T, Integrable (d (2*t)) μ
  segment : ∀ t ∈ Ioc 0 T, ∀ᵐ p ∂μ, 0 ≤ g p ∧
    (∀ s, 0 < s → HasDerivAt (fun u => v u p) (R s p - L s p) s) ∧
    (∀ s ∈ Ioo 0 t, ⟪L s p,v (2*t-s) p⟫_ℝ = ⟪v s p,L (2*t-s) p⟫_ℝ) ∧
    (∀ s ∈ Ioo 0 t, |⟪R s p,v (2*t-s) p⟫_ℝ| ≤ g p ∧
      |⟪v s p,R (2*t-s) p⟫_ℝ| ≤ g p) ∧
    Tendsto (fun s => ⟪v s p,v (2*t-s) p⟫_ℝ) (𝓝[>] (0:ℝ)) (𝓝 (d (2*t) p))


namespace ChartColumns
variable {μ P}
variable [Countable ι] {e : HilbertBasis ι ℝ H} (C : ChartColumns μ P T)

theorem outer_error {s : ℝ} (hs : s ∈ Ioc 0 T) :
    |(∑' i, ‖adjoint (P.V s) (e i)‖ ^ 2) - ∫ p, C.d (2*s) p ∂μ| ≤ 2*(∫ p, C.g p ∂μ)*s := by
  have hv := C.mem s hs
  have he := whole_mass μ (C.v s) hv e
  have hi₀ := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  rw [C.eq s hs,he.tsum_eq,← integral_sub hi₀ (C.integrable s hs),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hb : ∀ᵐ p ∂μ, ‖‖C.v s p‖^2 - C.d (2*s) p‖ ≤ 2*C.g p*s := by
    filter_upwards [C.segment s hs] with p hp
    rw [Real.norm_eq_abs]
    exact column_segment (fun u => C.v u p) (fun u => C.L u p) (fun u => C.R u p)
      _ _ _ hs.1 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
  have hi := hi₀.sub (C.integrable s hs)
  refine (integral_mono_ae hi.norm ((C.ig.const_mul 2).mul_const s) hb).trans_eq ?_
  rw [integral_mul_const, integral_const_mul]


theorem outer_limit (ht : ∀ i, t i ∈ Ioc 0 T) (hlim : Tendsto t l (𝓝 0)) :
    Tendsto (fun i => (∑' k, ‖adjoint (P.V (t i)) (e k)‖ ^ 2) -
      ∫ p, C.d (2*t i) p ∂μ) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hr := hlim.const_mul (2*(∫ p, C.g p ∂μ))
  rw [mul_zero] at hr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ hr
  intro i
  rw [Real.norm_eq_abs]
  exact C.outer_error (ht i)

theorem diagonal_limit (f : HilbertBasis κ ℝ (Lp ℝ 2 μ)) (h : P.Estimates e T M)
    (ht : ∀ i, t i ∈ Ioc 0 T) (hlim : Tendsto t l (𝓝 0)) :
    Tendsto (fun i => mass e (P.innerPath.U (t i)) -
      ∫ p, C.d (2*t i) p ∂μ) l (𝓝 0) := by
  have hr := (C.outer_limit (e:=e) ht hlim).sub (h.mass_limit f ht hlim)
  rw [sub_zero] at hr
  refine hr.congr' (Eventually.of_forall fun i => ?_)
  ring
end ChartColumns

#print axioms ChartColumns.outer_error
#print axioms ChartColumns.outer_limit
#print axioms ChartColumns.diagonal_limit
end Knot036.ShortIndex
end
