import FrameIndex

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1250000

open Set MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace

namespace Knot036.ShortIndex

variable {σ τ : Type*} [AddCommGroup σ] [Module ℝ σ] [AddCommGroup τ] [Module ℝ τ]
  (P : Excision.Piece σ τ)

theorem first_extend (u : P.X) (v : P.H)
    (hr : ∀ a, ⟪v, P.J (P.src a)⟫_ℝ = ⟪P.D u, P.D (P.src a)⟫_ℝ) (w : P.X) :
    ⟪v, P.J w⟫_ℝ = ⟪P.D u, P.D w⟫_ℝ := by
  have hLeft : Continuous (fun z : P.X => ⟪v, P.J z⟫_ℝ) :=
    continuous_const.inner P.J.continuous
  have hRight : Continuous (fun z : P.X => ⟪P.D u, P.D z⟫_ℝ) :=
    continuous_const.inner P.D.continuous
  have hCore : range P.src ⊆ {z : P.X | ⟪v, P.J z⟫_ℝ = ⟪P.D u, P.D z⟫_ℝ} := by
    rintro _ ⟨a, rfl⟩
    exact hr a
  exact closure_minimal hCore (isClosed_eq hLeft hRight) (P.source_dense w)

theorem second_extend (u : P.X) (v : P.Y)
    (hr : ∀ a, ⟪P.D (P.src a), v⟫_ℝ = ⟪P.J (P.src a), P.J u⟫_ℝ) (w : P.X) :
    ⟪P.D w, v⟫_ℝ = ⟪P.J w, P.J u⟫_ℝ := by
  have hLeft : Continuous (fun z : P.X => ⟪P.D z, v⟫_ℝ) :=
    P.D.continuous.inner continuous_const
  have hRight : Continuous (fun z : P.X => ⟪P.J z, P.J u⟫_ℝ) :=
    P.J.continuous.inner continuous_const
  have hCore : range P.src ⊆ {z : P.X | ⟪P.D z, v⟫_ℝ = ⟪P.J z, P.J u⟫_ℝ} := by
    rintro _ ⟨a, rfl⟩
    exact hr a
  exact closure_minimal hCore (isClosed_eq hLeft hRight) (P.source_dense w)

private theorem integrate_column_pairing {α E F G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (μ : Measure α) (u : α → E) (v : α → F) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (L : E →L[ℝ] G) (a : F) (b : G) (x : Lp ℝ 2 μ)
    (h : ∀ᵐ p ∂μ, ⟪v p, a⟫_ℝ = ⟪L (u p), b⟫_ℝ) :
    ⟪whole μ v hv x, a⟫_ℝ = ⟪L (whole μ u hu x), b⟫_ℝ := by
  let j : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ := LinearIsometry.id
  have hL := columnMap_comp j u hu L
  calc
    _ = ∫ p, x p * ⟪v p, a⟫_ℝ ∂μ := columnMap_inner j v hv x a
    _ = ∫ p, x p * ⟪L (u p), b⟫_ℝ ∂μ := by
      apply integral_congr_ae
      filter_upwards [h] with p hp
      exact congrArg (fun r : ℝ => x p * r) hp
    _ = ⟪whole μ (fun p => L (u p)) (hu.continuousLinearMap_comp L) x, b⟫_ℝ :=
      (columnMap_inner j (fun p => L (u p)) (hu.continuousLinearMap_comp L) x b).symm
    _ = _ := congrArg (fun y : G => ⟪y, b⟫_ℝ) (DFunLike.congr_fun hL x).symm

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

theorem frame_first (u : α → P.X) (v : α → P.H) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hr : ∀ᵐ p ∂μ, ∀ a, ⟪v p, P.J (P.src a)⟫_ℝ = ⟪P.D (u p), P.D (P.src a)⟫_ℝ)
    (x : Lp ℝ 2 μ) (w : P.X) :
    ⟪whole μ v hv x, P.J w⟫_ℝ = ⟪P.D (whole μ u hu x), P.D w⟫_ℝ := by
  refine integrate_column_pairing μ u v hu hv P.D (P.J w) (P.D w) x ?_
  filter_upwards [hr] with p hp
  exact first_extend P (u p) (v p) hp w

theorem frame_second (u : α → P.X) (v : α → P.Y) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hr : ∀ᵐ p ∂μ, ∀ a, ⟪P.D (P.src a), v p⟫_ℝ = ⟪P.J (P.src a), P.J (u p)⟫_ℝ)
    (w : P.X) (y : Lp ℝ 2 μ) :
    ⟪P.D w, whole μ v hv y⟫_ℝ = ⟪P.J w, P.J (whole μ u hu y)⟫_ℝ := by
  have h := integrate_column_pairing μ u v hu hv P.J (P.D w) (P.J w) y (by
    filter_upwards [hr] with p hp
    exact (real_inner_comm (P.D w) (v p)).trans
      ((second_extend P (u p) (v p) hp w).trans (real_inner_comm (P.J (u p)) (P.J w))))
  exact (real_inner_comm (whole μ v hv y) (P.D w)).trans
    (h.trans (real_inner_comm (P.J w) (P.J (whole μ u hu y))))

#print axioms first_extend
#print axioms second_extend
#print axioms frame_first
#print axioms frame_second
end Knot036.ShortIndex

