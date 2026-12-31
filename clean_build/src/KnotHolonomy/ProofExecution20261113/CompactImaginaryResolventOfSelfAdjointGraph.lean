import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.CompactImaginaryResolventOfSelfAdjointGraph

universe u

open Set Filter Complex Submodule
open scoped _root_.Topology InnerProductSpace

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B447:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "ACTUAL_GRAPH_BOUND_START"

private theorem imaginary_shift_lower_bound
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (G : Submodule ℂ (H × H)) (hG : G.adjoint = G)
    (a : ℂ) (ha : a = Complex.I ∨ a = -Complex.I) (w : G) :
    ‖w‖ ≤ ‖w.1.2 + a • w.1.1‖ := by
  have hw : w.1 ∈ G.adjoint := by rw [hG]; exact w.2
  have hInner : inner ℂ w.1.2 w.1.1 = inner ℂ w.1.1 w.1.2 :=
    sub_eq_zero.mp ((Submodule.mem_adjoint_iff G w.1).1 hw w.1.1 w.1.2 w.2)
  have hImag : (inner ℂ w.1.2 w.1.1).im = 0 := by
    have h : (inner ℂ w.1.2 w.1.1).im = -(inner ℂ w.1.1 w.1.2).im :=
      inner_im_symm (𝕜 := ℂ) w.1.2 w.1.1
    rw [← hInner] at h
    linarith
  have hRe : RCLike.re (inner ℂ w.1.2 (a • w.1.1)) = 0 := by
    rw [inner_smul_right]
    change (a * inner ℂ w.1.2 w.1.1).re = 0
    rcases ha with rfl | rfl <;> simp [Complex.mul_re, hImag]
  have hUnit : ‖a‖ = 1 := by
    rcases ha with rfl | rfl <;> simp
  have hSquare : ‖w.1.2 + a • w.1.1‖ ^ 2 = ‖w.1.2‖ ^ 2 + ‖w.1.1‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), hRe, norm_smul, hUnit]
    ring
  change max ‖w.1.1‖ ‖w.1.2‖ ≤ _
  apply max_le
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hSquare]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hSquare]
    exact le_add_of_nonneg_right (sq_nonneg _)

run_cmd recordBoundary "ACTUAL_GRAPH_BOUND_END"
run_cmd recordBoundary "ACTUAL_GRAPH_RANGE_START"

private theorem imaginary_shift_range_eq_top
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : Submodule ℂ (H × H)) (hClosed : IsClosed (G : Set (H × H))) (hG : G.adjoint = G)
    (a : ℂ) (ha : a = Complex.I ∨ a = -Complex.I)
    (T : G →L[ℂ] H) (hT : ∀ w : G, T w = w.1.2 + a • w.1.1)
    (hAnti : AntilipschitzWith 1 T) :
    T.toLinearMap.range = ⊤ := by
  let _ : CompleteSpace G := IsClosed.completeSpace_coe (hs := hClosed)
  have hClosedRange : IsClosed (T.toLinearMap.range : Set H) :=
    hAnti.isClosed_range T.uniformContinuous
  have hStar : star a = -a := by
    rcases ha with rfl | rfl <;> apply Complex.ext <;> simp
  have hOpposite : -a = Complex.I ∨ -a = -Complex.I := by
    rcases ha with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)
  have hOrth : T.toLinearMap.rangeᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro y hy
    have hMem : (y, a • y) ∈ G := by
      rw [← hG, Submodule.mem_adjoint_iff]
      intro p q hpq
      let w : G := ⟨(p, q), hpq⟩
      have hTw : T w ∈ T.toLinearMap.range := ⟨w, rfl⟩
      have hz : inner ℂ (T w) y = 0 :=
        (Submodule.mem_orthogonal _ y).1 hy (T w) hTw
      rw [hT w, inner_add_left, inner_smul_left] at hz
      change inner ℂ q y + star a * inner ℂ p y = 0 at hz
      rw [hStar, neg_mul, ← sub_eq_add_neg] at hz
      simpa only [inner_smul_right] using hz
    let w : G := ⟨(y, a • y), hMem⟩
    have hw : ‖w‖ ≤ ‖a • y + (-a) • y‖ :=
      imaginary_shift_lower_bound G hG (-a) hOpposite w
    have hw' : ‖w‖ ≤ 0 := by
      simpa only [neg_smul, add_neg_cancel, norm_zero] using hw
    have hwZero : w = 0 := norm_eq_zero.mp (le_antisymm hw' (norm_nonneg _))
    exact (Submodule.mem_bot ℂ).2 (congrArg (fun z : G => z.1.1) hwZero)
  rw [← hClosedRange.submodule_topologicalClosure_eq,
    ← Submodule.orthogonal_orthogonal_eq_closure, hOrth, Submodule.bot_orthogonal_eq_top]

run_cmd recordBoundary "ACTUAL_GRAPH_RANGE_END"
run_cmd recordBoundary "PUBLIC_BOTH_RESOLVENTS_START"

theorem original_imaginary_shifts_closed_self_adjoint_graph_compact_resolvents :
∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
  ∀ D : H →ₗ.[ℂ] H,
    Dense (D.domain : Set H) → IsClosed (D.graph : Set (H × H)) → D.adjoint = D →
    let G := D.graph;
    let j : G →L[ℂ] H := (ContinuousLinearMap.fst ℂ H H).comp G.subtypeL;
    let F : G →L[ℂ] H := (ContinuousLinearMap.snd ℂ H H).comp G.subtypeL;
    IsCompactOperator j →
    ∀ a : ℂ, a = Complex.I ∨ a = -Complex.I →
      ∃ (S : H →L[ℂ] G) (R : H →L[ℂ] H),
        (∀ x : H, F (S x) + a • j (S x) = x) ∧
        (∀ w : G, S (F w + a • j w) = w) ∧
        (∀ x : H, ‖S x‖ ≤ ‖x‖) ∧
        R = j.comp S ∧ IsCompactOperator R ∧
        (∀ x : H, (R x, x - a • R x) ∈ D.graph) ∧
        (∀ x : H, ‖R x‖ ≤ ‖x‖) := by
  intro H _ _ _ D hDense hClosed hSelf
  dsimp only
  intro hCompact a ha
  let G := D.graph
  let j : G →L[ℂ] H := (ContinuousLinearMap.fst ℂ H H).comp G.subtypeL
  let F : G →L[ℂ] H := (ContinuousLinearMap.snd ℂ H H).comp G.subtypeL
  let T : G →L[ℂ] H := F + a • j
  have hG : G.adjoint = G := by
    change D.graph.adjoint = D.graph
    rw [← LinearPMap.adjoint_graph_eq_graph_adjoint hDense, hSelf]
  have hT (w : G) : T w = w.1.2 + a • w.1.1 := rfl
  have hLower (w : G) : ‖w‖ ≤ ‖T w‖ := by
    rw [hT]
    exact imaginary_shift_lower_bound G hG a ha w
  have hAnti : AntilipschitzWith 1 T := by
    apply AntilipschitzWith.of_le_mul_dist
    intro w v
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm, map_sub] using hLower (w - v)
  have hRange : T.toLinearMap.range = ⊤ :=
    imaginary_shift_range_eq_top G hClosed hG a ha T hT hAnti
  let e : G ≃ₗ[ℂ] H :=
    LinearEquiv.ofBijective T.toLinearMap ⟨hAnti.injective, LinearMap.range_eq_top.mp hRange⟩
  have hForward (x : H) : T (e.symm x) = x := e.apply_symm_apply x
  have hBound (x : H) : ‖e.symm x‖ ≤ ‖x‖ := by
    simpa only [hForward] using hLower (e.symm x)
  let S : H →L[ℂ] G :=
    e.symm.toLinearMap.mkContinuous 1 (fun x => by
      change ‖e.symm x‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact hBound x)
  let R : H →L[ℂ] H := j.comp S
  have hInverse (x : H) : F (S x) + a • j (S x) = x := hForward x
  refine ⟨S, R, hInverse, e.symm_apply_apply, hBound, rfl, hCompact.comp_clm S, ?_, ?_⟩
  · intro x
    have hx : x - a • R x = F (S x) := by
      change x - a • j (S x) = F (S x)
      exact sub_eq_iff_eq_add.mpr (hInverse x).symm
    rw [hx]
    exact (S x).2
  · intro x
    change ‖(S x).1.1‖ ≤ ‖x‖
    exact (le_max_left ‖(S x).1.1‖ ‖(S x).1.2‖).trans (hBound x)

run_cmd recordBoundary "PUBLIC_BOTH_RESOLVENTS_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.CompactImaginaryResolventOfSelfAdjointGraph
