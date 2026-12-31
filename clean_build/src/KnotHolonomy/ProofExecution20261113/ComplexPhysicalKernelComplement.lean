import KnotHolonomy.ProofExecution20261113.ComplexCompactEmbeddingClosedRange
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.ComplexPhysicalKernelComplement

universe u v w

open Set Filter Submodule
open scoped _root_.Topology

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B400:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "PROJECTION_AND_RANGE_PROOF_START"

theorem physical_kernel_complement_and_range_inverse :
∀ (E : Type u) (F : Type v) (H : Type w)
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  (i : E →L[ℂ] F) (T : E →L[ℂ] H) (C : ℝ), Function.Injective i → 0 < C →
  (∀ x : E, ‖x‖ ≤ C * (‖i x‖ + ‖T x‖)) →
  (∀ x : ℕ → E, (∀ n, ‖x n‖ ≤ 1) →
    ∃ (y : F) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => i (x (φ n))) atTop (𝓝 y)) →
  let W := T.ker.map i.toLinearMap;
  let N := Wᗮ.comap i.toLinearMap;
  FiniteDimensional ℂ T.ker ∧ FiniteDimensional ℂ W ∧
  IsClosed (W : Set F) ∧ IsClosed (N : Set E) ∧ IsClosed (T.range : Set H) ∧
  (∃ e : T.ker ≃L[ℂ] W, ∀ x : T.ker, (e x : F) = i x) ∧
  ∃ (P : E →L[ℂ] E) (B : ℝ), 0 < B ∧
    (∀ x : E, P x ∈ T.ker ∧ x - P x ∈ N) ∧
    (∀ x : E, x ∈ T.ker → P x = x) ∧
    (∀ x : E, P x = 0 ↔ x ∈ N) ∧
    (∀ x : E, x ∈ N → ‖x‖ ≤ B * ‖T x‖) ∧
    (∀ y : H, y ∈ T.range → ∃! x : E, x ∈ N ∧ T x = y) ∧
    ∃ R : T.range →L[ℂ] E,
      (∀ y : T.range, R y ∈ N ∧ T (R y) = y ∧ ‖R y‖ ≤ B * ‖y‖) ∧
      (∀ x : E, ∀ h : T x ∈ T.range, R ⟨T x, h⟩ = x - P x) := by
  intro E F H _ _ _ _ _ _ _ _ i T C hi hC hest hseq
  dsimp only
  obtain ⟨hfinite, hclosedRange, C', hC', hgraph, _⟩ :=
    ComplexCompactEmbeddingClosedRange.finite_kernel_closed_range_of_compact_embedding
      E F H i T C hC hest hseq
  let _ : FiniteDimensional ℂ T.ker := hfinite
  let W := T.ker.map i.toLinearMap
  let N := Wᗮ.comap i.toLinearMap
  let _ : FiniteDimensional ℂ W := by dsimp only [W]; infer_instance
  have hW : IsClosed (W : Set F) := W.closed_of_finiteDimensional
  have hN : IsClosed (N : Set E) := W.isClosed_orthogonal.preimage i.continuous
  let _ : CompleteSpace W := IsClosed.completeSpace_coe (hs := hW)
  let _ : CompleteSpace T.ker := IsClosed.completeSpace_coe (hs := T.isClosed_ker)
  let e : T.ker ≃L[ℂ] W := (Submodule.equivMapOfInjective i.toLinearMap hi T.ker).toContinuousLinearEquiv
  have he (x : T.ker) : (e x : F) = i x := rfl
  let P : E →L[ℂ] E :=
    T.ker.subtypeL.comp (e.symm.toContinuousLinearMap.comp (W.orthogonalProjectionOnto.comp i))
  have hPker (x : E) : P x ∈ T.ker := (e.symm (W.orthogonalProjectionOnto (i x))).property
  have hPimage (x : E) : i (P x) = W.starProjection (i x) := by
    change i ((e.symm (W.orthogonalProjectionOnto (i x)) : T.ker) : E) =
      (W.orthogonalProjectionOnto (i x) : F)
    rw [← he, e.apply_symm_apply]
  have hresidual (x : E) : x - P x ∈ N := by
    change i (x - P x) ∈ Wᗮ
    rw [map_sub, hPimage]
    exact sub_starProjection_mem_orthogonal (K := W) (i x)
  have hfix (x : E) (hx : x ∈ T.ker) : P x = x := by
    apply hi
    rw [hPimage]
    exact W.starProjection_eq_self_iff.mpr ⟨x, hx, rfl⟩
  have hzero (x : E) : P x = 0 ↔ x ∈ N := by
    constructor
    · intro hx
      simpa only [hx, sub_zero] using hresidual x
    · intro hx
      apply hi
      rw [map_zero, hPimage]
      exact W.starProjection_apply_eq_zero_iff.mpr hx
  let B : ℝ := (1 + ‖P‖) * C'
  have hB : 0 < B := mul_pos (by positivity) hC'
  have hphysical (x : E) (hx : x ∈ N) : ‖x‖ ≤ B * ‖T x‖ := by
    let z : E := x - T.ker.starProjection x
    have hz : z ∈ T.kerᗮ := sub_starProjection_mem_orthogonal (K := T.ker) x
    have hπ : T.ker.starProjection x ∈ T.ker := T.ker.starProjection_apply_mem x
    have hTπ : T (T.ker.starProjection x) = 0 := hπ
    have hTz : T z = T x := by
      dsimp [z]
      rw [map_sub, hTπ, sub_zero]
    have hPz : P z = -(T.ker.starProjection x) := by
      dsimp [z]
      rw [map_sub, (hzero x).2 hx, hfix _ hπ, zero_sub]
    have hdecomp : z - P z = x := by
      rw [hPz, sub_neg_eq_add]
      exact sub_add_cancel _ _
    calc
      ‖x‖ = ‖z - P z‖ := congrArg norm hdecomp.symm
      _ ≤ ‖z‖ + ‖P z‖ := norm_sub_le _ _
      _ ≤ ‖z‖ + ‖P‖ * ‖z‖ := add_le_add_right (P.le_opNorm z) _
      _ = (1 + ‖P‖) * ‖z‖ := by rw [add_mul, one_mul]
      _ ≤ B * ‖T x‖ := by
        change (1 + ‖P‖) * ‖z‖ ≤ ((1 + ‖P‖) * C') * ‖T x‖
        rw [mul_assoc, ← hTz]
        exact mul_le_mul_of_nonneg_left (hgraph z hz) (by positivity)
  have hTresidual (x : E) : T (x - P x) = T x := by
    have hz : T (P x) = 0 := hPker x
    rw [map_sub, hz, sub_zero]
  have hpreimage (y : H) (hy : y ∈ T.range) : ∃! x : E, x ∈ N ∧ T x = y := by
    obtain ⟨x, hx⟩ := hy
    refine ⟨x - P x, ⟨hresidual x, (hTresidual x).trans hx⟩, ?_⟩
    intro z hz
    apply sub_eq_zero.mp
    have hdiff : z - (x - P x) ∈ N := N.sub_mem hz.1 (hresidual x)
    have hTx : T x = y := hx
    have hTdiff : T (z - (x - P x)) = 0 := by
      rw [map_sub, hz.2, hTresidual, hTx, sub_self]
    have hnorm := hphysical _ hdiff
    rw [hTdiff, norm_zero, mul_zero] at hnorm
    exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
  let r (y : T.range) : E := Classical.choose (hpreimage y y.property)
  have hr (y : T.range) : (r y ∈ N ∧ T (r y) = y) ∧
      ∀ z : E, (z ∈ N ∧ T z = y) → z = r y :=
    Classical.choose_spec (hpreimage y y.property)
  let rLinear : T.range →ₗ[ℂ] E :=
    { toFun := r
      map_add' := by
        intro y z
        symm
        apply (hr (y + z)).2
        exact ⟨N.add_mem (hr y).1.1 (hr z).1.1, by rw [map_add, (hr y).1.2, (hr z).1.2]; rfl⟩
      map_smul' := by
        intro a y
        symm
        apply (hr (a • y)).2
        exact ⟨N.smul_mem a (hr y).1.1, by rw [map_smul, (hr y).1.2]; rfl⟩ }
  have hrBound (y : T.range) : ‖rLinear y‖ ≤ B * ‖y‖ := by
    change ‖r y‖ ≤ B * ‖(y : H)‖
    calc
      ‖r y‖ ≤ B * ‖T (r y)‖ := hphysical _ (hr y).1.1
      _ = B * ‖(y : H)‖ := by rw [(hr y).1.2]
  let R : T.range →L[ℂ] E := rLinear.mkContinuous B hrBound
  refine ⟨hfinite, inferInstance, hW, hN, hclosedRange, ⟨e, he⟩, P, B, hB,
    fun x => ⟨hPker x, hresidual x⟩, hfix, hzero, hphysical, hpreimage, R, ?_, ?_⟩
  · intro y
    exact ⟨(hr y).1.1, (hr y).1.2, hrBound y⟩
  · intro x hx
    exact ((hr ⟨T x, hx⟩).2 _ ⟨hresidual x, hTresidual x⟩).symm

run_cmd recordBoundary "EXACT_WHOLE_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.ComplexPhysicalKernelComplement
