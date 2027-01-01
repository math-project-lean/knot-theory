import ApproximateIndex
import ColumnParseval
import ColumnSegment

/-! Recover the local diagonal without a heat semigroup law.
The column Hilbert space may be a closed subspace of an ambient L².
The base may include an extra finite frame index. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 410000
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

theorem mass_adjoint {e : HilbertBasis ι ℝ H} {A : H →L[ℝ] H} {c : ℝ}
    (ha : HSBound e A c) : mass e A = mass e (adjoint A) := by
  have h := (pair ha (ha.adjoint_bound e)).2.1
  have hl (F : H →L[ℝ] H) : tr e ((adjoint F).comp F) = mass e F := by
    simp only [tr,diag,comp_apply,adjoint_inner_left,real_inner_self_eq_norm_sq,mass]
  rw [← hl, ← hl, adjoint_adjoint]
  exact h

structure Columns (μ : Measure α) (e : HilbertBasis ι ℝ H)
    (A : Approximation H) (T : ℝ) where
  v : ℝ → α → H
  L : ℝ → α → H
  R : ℝ → α → H
  d : ℝ → α → ℝ
  g : α → ℝ
  ig : Integrable g μ
  meas : ∀ s ∈ Ioc 0 T, AEStronglyMeasurable (v s) μ
  sq : ∀ s ∈ Ioc 0 T, Integrable (fun p => ‖v s p‖ ^ 2) μ
  read : ∀ s ∈ Ioc 0 T, ∀ i,
    ‖adjoint (A.U s) (e i)‖ ^ 2 = ∫ p, ⟪v s p,e i⟫_ℝ ^ 2 ∂μ
  integrable : ∀ t ∈ Ioc 0 T, Integrable (d (2*t)) μ
  segment : ∀ t ∈ Ioc 0 T, ∀ᵐ p ∂μ, 0 ≤ g p ∧
    (∀ s, 0 < s → HasDerivAt (fun u => v u p) (R s p - L s p) s) ∧
    (∀ s ∈ Ioo 0 t, ⟪L s p,v (2*t-s) p⟫_ℝ = ⟪v s p,L (2*t-s) p⟫_ℝ) ∧
    (∀ s ∈ Ioo 0 t, |⟪R s p,v (2*t-s) p⟫_ℝ| ≤ g p ∧
      |⟪v s p,R (2*t-s) p⟫_ℝ| ≤ g p) ∧
    Tendsto (fun s => ⟪v s p,v (2*t-s) p⟫_ℝ) (𝓝[>] (0:ℝ)) (𝓝 (d (2*t) p))

namespace Columns
variable {μ : Measure α} {e : HilbertBasis ι ℝ H} {A : Approximation H}
  [Countable ι] (P : Columns μ e A T)

theorem diagonal_error (hA : Bounds A e T M) {s : ℝ} (hs : s ∈ Ioc 0 T) :
    |mass e (A.U s) - ∫ p, P.d (2*s) p ∂μ| ≤ 2*(∫ p, P.g p ∂μ)*s := by
  have he := column_parseval μ e (adjoint (A.U s)) (P.v s)
    (P.meas s hs) (P.sq s hs) (P.read s hs)
  rw [mass_adjoint (hA.size s hs),mass,he.tsum_eq,← integral_sub (P.sq s hs) (P.integrable s hs),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hb : ∀ᵐ p ∂μ, ‖‖P.v s p‖^2 - P.d (2*s) p‖ ≤ 2*P.g p*s := by
    filter_upwards [P.segment s hs] with p hp
    rw [Real.norm_eq_abs]
    exact column_segment (fun u => P.v u p) (fun u => P.L u p) (fun u => P.R u p)
      _ _ _ hs.1 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
  have hi := (P.sq s hs).sub (P.integrable s hs)
  refine (integral_mono_ae hi.norm ((P.ig.const_mul 2).mul_const s) hb).trans_eq ?_
  rw [integral_mul_const, integral_const_mul]

theorem diagonal_limit (hA : Bounds A e T M) (ht : ∀ i, t i ∈ Ioc 0 T)
    (hlim : Tendsto t l (𝓝 0)) :
    Tendsto (fun i => mass e (A.U (t i)) - ∫ p, P.d (2*t i) p ∂μ) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hr := hlim.const_mul (2*(∫ p, P.g p ∂μ))
  rw [mul_zero] at hr
  refine squeeze_zero (fun i => norm_nonneg _) ?_ hr
  intro i
  rw [Real.norm_eq_abs]
  exact P.diagonal_error hA (ht i)
end Columns

theorem diagonal_index [Countable ι] [Countable κ]
    (J : W →L[ℝ] H) (hJ : Function.Injective J)
    (D : W →L[ℝ] K) (hD : D.IsFredholm)
    (e : HilbertBasis ι ℝ H) (f : HilbertBasis κ ℝ K)
    {A : Approximation H} {B : Approximation K} (P : GreenPair A B)
    (hA : Bounds A e T M) (hB : Bounds B f T M) (hP : CrossBounds P e T M)
    (A₀ : ℝ → H →L[ℝ] W)
    (hU : ∀ s ∈ Ioc 0 T, J.comp (A₀ s) = A.U s)
    (hX : ∀ s ∈ Ioc 0 T, D.comp (A₀ s) = P.X s)
    (hdual : ∀ s ∈ Ioc 0 T, ∀ w y, ⟪D w, B.U s y⟫_ℝ = ⟪J w, P.Y s y⟫_ℝ)

    {μ : Measure α} {ν : Measure β} (C : Columns μ e A T) (F : Columns ν f B T)
    (ht : ∀ i, t i ∈ Ioc 0 T) (hlim : Tendsto t l (𝓝 0)) :
    Tendsto (fun i => (∫ p, C.d (2*t i) p ∂μ) - ∫ q, F.d (2*t i) q ∂ν)
      l (𝓝 (D.index : ℝ)) := by
  have hi := approximate_index J hJ D hD e f P hA hB hP A₀ hU hX hdual ht hlim
  have hr := (hi.sub (C.diagonal_limit hA ht hlim)).add (F.diagonal_limit hB ht hlim)
  rw [sub_zero,add_zero] at hr
  refine hr.congr' (Eventually.of_forall fun i => ?_)
  ring

#print axioms mass_adjoint
#print axioms Columns.diagonal_error
#print axioms Columns.diagonal_limit
#print axioms diagonal_index
end Knot036.ShortIndex
end
