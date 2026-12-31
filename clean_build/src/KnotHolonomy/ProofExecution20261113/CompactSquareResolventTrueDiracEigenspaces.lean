import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.CompactSquareResolventTrueDiracEigenspaces

universe u

open Set Submodule LinearMap Module Complex
open scoped _root_.Topology InnerProductSpace

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B459:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "ACTUAL_EIGENVALUE_INTERVAL_START"

private theorem actual_eigenvalue_in_positive_unit_interval
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : H →L[ℂ] H) (hPositive : K.IsPositive) (hInjective : Function.Injective K)
    (hNorm : ∀ v : H, ‖K v‖ ≤ ‖v‖) (a : ℂ) (v : H)
    (hv : v ≠ 0) (hMember : v ∈ Module.End.eigenspace K.toLinearMap a) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ a = (t : ℂ) := by
  have hSymm : K.toLinearMap.IsSymmetric := hPositive.isSymmetric
  have hEigen : Module.End.HasEigenvalue K.toLinearMap a :=
    Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨hMember, hv⟩)
  have hReal : (a.re : ℂ) = a :=
    (RCLike.conj_eq_iff_re (K := ℂ)).mp (hSymm.conj_eigenvalue_eq_self hEigen)
  have hRealEigen : Module.End.HasEigenvalue K.toLinearMap (a.re : ℂ) := hReal.symm ▸ hEigen
  have hNonneg : 0 ≤ a.re := by
    apply eigenvalue_nonneg_of_nonneg (𝕜 := ℂ) hRealEigen
    intro w
    change 0 ≤ RCLike.re (inner ℂ w (K w))
    rw [inner_re_symm (𝕜 := ℂ) w (K w)]
    exact hPositive.re_inner_nonneg_left w
  have hApply : K v = a • v := Module.End.mem_eigenspace_iff.mp hMember
  have ha : a ≠ 0 := by
    intro ha
    apply hv
    apply hInjective
    rw [hApply, ha, zero_smul, map_zero]
  have hReNe : a.re ≠ 0 := by
    intro h
    apply ha
    rw [← hReal, h, Complex.ofReal_zero]
  have hProduct : a.re * ‖v‖ ≤ 1 * ‖v‖ := by
    have h := hNorm v
    rw [hApply, ← hReal, norm_smul, Complex.norm_of_nonneg hNonneg] at h
    simpa only [one_mul] using h
  exact ⟨a.re, lt_of_le_of_ne hNonneg hReNe.symm,
    (mul_le_mul_iff_of_pos_right (norm_pos_iff.mpr hv)).mp hProduct, hReal.symm⟩

run_cmd recordBoundary "ACTUAL_EIGENVALUE_INTERVAL_END"
run_cmd recordBoundary "ACTUAL_SQUARE_GRAPH_EIGENSPACE_START"

private theorem actual_square_graph_eigenspace
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : H →ₗ.[ℂ] H) (K : H →L[ℂ] H)
    (hGraph : ∀ x y : H, K x = y ↔ ∃ z : H, (y, z) ∈ D.graph ∧ (z, x - y) ∈ D.graph)
    (t : ℝ) (ht : 0 < t) (v : H) :
    v ∈ Module.End.eigenspace K.toLinearMap (t : ℂ) ↔
    ∃ w : H, (v, w) ∈ D.graph ∧ (w, (((t : ℂ)⁻¹ - 1) : ℂ) • v) ∈ D.graph := by
  let c : ℂ := (t : ℂ)
  have hc : c ≠ 0 := by
    change (t : ℂ) ≠ 0
    exact_mod_cast ne_of_gt ht
  have hShift : c⁻¹ • v - v = (c⁻¹ - 1) • v := by rw [sub_smul, one_smul]
  rw [Module.End.mem_eigenspace_iff]
  change K v = c • v ↔
    ∃ w : H, (v, w) ∈ D.graph ∧ (w, (c⁻¹ - 1) • v) ∈ D.graph
  rw [← hShift, ← hGraph (c⁻¹ • v) v]
  constructor
  · intro h
    rw [map_smul, h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · intro h
    rw [map_smul] at h
    calc
      K v = c • (c⁻¹ • K v) := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
      _ = c • v := congrArg (fun w : H => c • w) h

run_cmd recordBoundary "ACTUAL_SQUARE_GRAPH_EIGENSPACE_END"
run_cmd recordBoundary "PUBLIC_SAME_SQUARE_EIGENSPACES_START"

theorem original_same_compact_square_resolvent_dirac_squared_eigenspaces :
∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (D : H →ₗ.[ℂ] H) (K : H →L[ℂ] H),
  K.IsPositive → IsCompactOperator K → Function.Injective K →
  (∀ x : H, ‖K x‖ ≤ ‖x‖) →
  (∀ x y : H, K x = y ↔ ∃ z : H, (y, z) ∈ D.graph ∧ (z, x - y) ∈ D.graph) →
  let E := fun a : ℂ => Module.End.eigenspace K.toLinearMap a;
  E 0 = ⊥ ∧
  (∀ a : ℂ, a ≠ 0 → FiniteDimensional ℂ (E a)) ∧
  OrthogonalFamily ℂ (fun a : ℂ => E a) (fun a => (E a).subtypeₗᵢ) ∧
  (⨆ a : ℂ, E a).topologicalClosure = ⊤ ∧
  (∀ (a : ℂ) (v : H), v ≠ 0 → v ∈ E a → ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ a = (t : ℂ)) ∧
  (∀ (t : ℝ), 0 < t → ∀ v : H, v ∈ E (t : ℂ) ↔
    ∃ w : H, (v, w) ∈ D.graph ∧ (w, (((t : ℂ)⁻¹ - 1) : ℂ) • v) ∈ D.graph) := by
  intro H _ _ _ D K hPositive hCompact hInjective hNorm hGraph
  dsimp only
  let E := fun a : ℂ => Module.End.eigenspace K.toLinearMap a
  have hSymm : K.toLinearMap.IsSymmetric := hPositive.isSymmetric
  have hZero : E 0 = ⊥ := by
    change Module.End.eigenspace K.toLinearMap 0 = ⊥
    rw [Module.End.eigenspace_zero]
    exact LinearMap.ker_eq_bot.mpr hInjective
  have hFinite (a : ℂ) (ha : a ≠ 0) : FiniteDimensional ℂ (E a) :=
    ContinuousLinearMap.finite_dimensional_eigenspace hCompact a ha
  have hOrthogonal : (⨆ a : ℂ, E a)ᗮ = ⊥ :=
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hCompact hPositive.isSymmetric
  have hDense : (⨆ a : ℂ, E a).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hOrthogonal, Submodule.bot_orthogonal_eq_top]
  exact ⟨hZero, hFinite, hSymm.orthogonalFamily_eigenspaces, hDense,
    actual_eigenvalue_in_positive_unit_interval K hPositive hInjective hNorm,
    actual_square_graph_eigenspace D K hGraph⟩

run_cmd recordBoundary "PUBLIC_SAME_SQUARE_EIGENSPACES_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.CompactSquareResolventTrueDiracEigenspaces
