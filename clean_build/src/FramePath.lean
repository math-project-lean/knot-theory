import TimeFamily
import FrameLimit
import FrameWeak
import FrameEvolution
import FrameCountable
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1550000
set_option maxRecDepth 9000
set_option linter.unusedSectionVars false
open Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace BigOperators InnerProductSpace
namespace Knot036.ShortIndex
open ContinuousLinearMap
variable {ι κ α β H K E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {T M : ℝ}

/-- All testing at time zero is on the supplied dense core. No independence
of charts or reconstruction from unconstrained frame coefficients is used. -/
structure Evolution {σ : Type*} (j : H →ₗᵢ[ℝ] Lp ℝ 2 μ) (a : σ → H)
    (v l r : TimeFamily μ H) (T M : ℝ) : Prop where
  positive : 0 < T
  finite : 0 ≤ M
  norm : ∀ t ∈ Ioc 0 T, ‖v.atTime 0 t‖ ≤ M
  size : ∀ t ∈ Ioc 0 T, (∫ p, ‖v.val t p‖ ^ 2 ∂μ) ≤ (M/t)^2
  residual : ∀ t ∈ Ioc 0 T, (∫ p, ‖r.val t p‖ ^ 2 ∂μ) ≤ (M*t)^2
  derivative : ∀ᵐ p ∂μ, ∀ t : ℝ, 0 < t →
    HasDerivAt (fun s => v.val s p) (r.val t p - l.val t p) t
  majorant : ∀ t : ℝ, 0 < t → ∃ g : α → ℝ, MemLp g 2 μ ∧
    ∀ᵐ p ∂μ, ∀ s ∈ Ioo (t/2) (2*t), ‖r.val s p - l.val s p‖ ≤ g p
  initial : ∀ i, ∃ g : α → ℝ, MemLp g 2 μ ∧
    (∀ t ∈ Ioc 0 T, ∀ᵐ p ∂μ, |⟪v.val t p,a i⟫_ℝ| ≤ g p) ∧
    (∀ᵐ p ∂μ, Tendsto (fun t => ⟪v.val t p,a i⟫_ℝ) (𝓝[>] 0) (𝓝 ((j (a i)) p)))

def SymmetricColumns (v l : TimeFamily μ H) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ t : ℝ, 0 < t →
  ∀ᵐ p ∂μ, ∀ᵐ q ∂μ, ⟪l.val s p,v.val t q⟫_ℝ = ⟪v.val s p,l.val t q⟫_ℝ

namespace Evolution
variable {σ : Type*} {j : H →ₗᵢ[ℝ] Lp ℝ 2 μ} {a : σ → H}
  {v l r : TimeFamily μ H} (h : Evolution j a v l r T M) (ha : DenseRange a)
  (hsym : SymmetricColumns v l)
local notation "start" => adjoint j.toContinuousLinearMap

include h in
theorem norm_bound (t : ℝ) (ht : t ∈ Ioc 0 T) :
    ‖v.atTime (start) t‖ ≤ M := by
  have hb := h.norm t ht
  rw [v.at_pos 0 t ht.1] at hb
  rw [v.at_pos (start) t ht.1]
  exact hb

include h in
theorem residual_bound (t : ℝ) (ht : t ∈ Ioc 0 T) : ‖r.atTime 0 t‖ ≤ M*t := by
  rw [r.at_pos 0 t ht.1]
  have hh := columnMap_opNorm (LinearIsometry.id : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ) _ (r.mem t ht.1)
  have hu := Real.sqrt_le_sqrt (h.residual t ht)
  rw [Real.sqrt_sq (mul_nonneg h.finite ht.1.le)] at hu
  exact hh.trans hu

include h in
theorem derivative_at (t : ℝ) (ht : 0 < t) (x : Lp ℝ 2 μ) :
    HasDerivAt (fun s => v.atTime (start) s x) (r.atTime 0 t x - l.atTime 0 t x) t :=
  frame_derivative μ v.val r.val l.val (v.atTime (start)) (r.atTime 0) (l.atTime 0)
    v.mem r.mem l.mem (v.at_pos _) (r.at_pos _) (l.at_pos _) h.derivative h.majorant t ht x

include h ha in
theorem initial_weak (x : Lp ℝ 2 μ) (y : H) :
    Tendsto (fun t => ⟪v.atTime (start) t x,y⟫_ℝ) (𝓝[>] 0)
      (𝓝 ⟪v.atTime (start) 0 x,y⟫_ℝ) :=
  frame_weak μ j a ha v.val (v.atTime (start)) h.positive h.finite h.norm_bound
    (fun t ht => v.mem t ht.1) (fun t ht => v.at_pos _ t ht.1)
    (by rw [v.at_zero,adjoint_adjoint]) h.initial x y

def outer (h : Evolution j a v l r T M) (ha : DenseRange a) (hs : SymmetricColumns v l) :
    OuterPath j where
  V := v.atTime (start)
  R := r.atTime 0
  L := l.atTime 0
  initial := by rw [v.at_zero,adjoint_adjoint]
  continuous := frame_strong _ _ _ h.positive h.finite h.norm_bound h.residual_bound
    h.derivative_at (fun s hs' t ht => v.symmetry l _ _ s hs' t ht (hs s hs' t ht)) (h.initial_weak ha)
  derivative := h.derivative_at
  symmetric s hs' t ht := v.symmetry l _ _ s hs' t ht (hs s hs' t ht)

theorem estimates (e : HilbertBasis ι ℝ H) :
    (h.outer ha hsym).Estimates e T M where
  nonneg := h.finite
  norm := h.norm_bound
  size t ht := v.at_hs (start) e t ht.1 (M/t) (div_nonneg h.finite ht.1.le) (h.size t ht)
  residual t ht := r.at_hs 0 e t ht.1 (M*t) (mul_nonneg h.finite ht.1.le) (h.residual t ht)

include h ha in
theorem countable (e : HilbertBasis ι ℝ H) : Countable ι := by
  refine frame_countable e j (v.atTime (start)) h.positive (M:=M) ?_ ?_
  · exact fun t ht => v.at_hs (start) e t ht.1 (M/t) (div_nonneg h.finite ht.1.le) (h.size t ht)
  intro x y
  have hi := h.initial_weak ha x y
  rw [v.at_zero,adjoint_inner_left] at hi
  exact hi

#print axioms norm_bound
#print axioms residual_bound
#print axioms derivative_at
#print axioms initial_weak
#print axioms outer
#print axioms estimates
#print axioms countable
end Evolution
end Knot036.ShortIndex
end
