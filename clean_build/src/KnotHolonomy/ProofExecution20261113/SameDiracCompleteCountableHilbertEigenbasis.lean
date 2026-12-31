import KnotHolonomy.ProofExecution20261113.CompactSquareResolventTrueDiracEigenspaces
import KnotHolonomy.ProofExecution20261113.DiracRestrictionToExactSquaredEigenspace
import KnotHolonomy.ProofExecution20261113.FinitePositiveSquareResolventLevels
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section

namespace KnotHolonomy.ProofExecution20261113.SameDiracCompleteCountableHilbertEigenbasis

universe u

open Set
open Filter
open LinearMap
open Module
open Complex
open scoped Topology
open scoped InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1300000

run_cmd Lean.logInfo "B464_ACTUAL_SQUARE_CLASSIFICATION_AND_FINITE_BASES"

theorem original_same_dirac_has_complete_countable_hilbert_eigenbasis :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (D : H →ₗ.[ℂ] H) (K : H →L[ℂ] H),
      Dense (D.domain : Set H) → D.adjoint = D →
      K.IsPositive → IsCompactOperator K → Function.Injective K →
      (∀ x : H, ‖K x‖ ≤ ‖x‖) →
      (∀ x y : H, K x = y ↔ ∃ z : H, (y, z) ∈ D.graph ∧ (z, x - y) ∈ D.graph) →
      let E := fun t : ℝ => Module.End.eigenspace K.toLinearMap (t : ℂ);
      let T := {t : ℝ // 0 < t ∧ t ≤ 1 ∧ Module.End.HasEigenvalue K.toLinearMap (t : ℂ)};
      let I := Σ t : T, Fin (Module.finrank ℂ (E t.1));
      Countable I ∧
      (∀ ε : ℝ, 0 < ε → Set.Finite {t : ℝ | ε ≤ t ∧ Module.End.HasEigenvalue K.toLinearMap (t : ℂ)}) ∧
      ∃ (b : HilbertBasis I ℂ H) (ev : I → ℝ),
        ∀ j : I,
          K (b j) = (j.1.1 : ℂ) • b j ∧
          (b j, (ev j : ℂ) • b j) ∈ D.graph ∧
          (ev j) ^ 2 = (j.1.1)⁻¹ - 1 := by
  classical
  intro H _ _ _ D K hDense hSelf hPositive hCompact hInjective hNorm hGraph
  dsimp only
  let EC := fun a : ℂ => Module.End.eigenspace K.toLinearMap a
  let E := fun t : ℝ => EC (t : ℂ)
  let levels : Set ℝ := {t : ℝ | 0 < t ∧ t ≤ 1 ∧ Module.End.HasEigenvalue K.toLinearMap (t : ℂ)}
  let T : Type := levels
  let I := Σ t : T, Fin (Module.finrank ℂ (E t.1))
  obtain ⟨_, hFinite, hOrth, hDenseSpan, hReal, hSquareGraph⟩ :=
    CompactSquareResolventTrueDiracEigenspaces.original_same_compact_square_resolvent_dirac_squared_eigenspaces
      H D K hPositive hCompact hInjective hNorm hGraph
  obtain ⟨hAbove, hPositiveCount⟩ :=
    FinitePositiveSquareResolventLevels.original_compact_square_resolvent_positive_eigenlevels_finite_and_countable
      H K hPositive.isSymmetric hCompact
  have hTCount : Countable T := by
    apply Set.Countable.to_subtype
    apply hPositiveCount.mono
    intro t ht
    exact ⟨ht.1, ht.2.2⟩
  have hICount : Countable I := by
    change Countable (Σ t : T, Fin (Module.finrank ℂ (E t.1)))
    infer_instance
  have hChoice (t : T) :
      ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ (E t.1))) ℂ (E t.1))
        (ev : Fin (Module.finrank ℂ (E t.1)) → ℝ),
        ∀ j, ((b j : H), (ev j : ℂ) • (b j : H)) ∈ D.graph ∧ (ev j) ^ 2 = t.1⁻¹ - 1 := by
    have ht : 0 < t.1 ∧ t.1 ≤ 1 ∧ Module.End.HasEigenvalue K.toLinearMap (t.1 : ℂ) := t.2
    have hFiniteT : FiniteDimensional ℂ (E t.1) := hFinite (t.1 : ℂ) (Complex.ofReal_ne_zero.mpr ht.1.ne')
    obtain ⟨L, hLGraph, hLSym, hSquare, b, ev, hEigen⟩ :=
      DiracRestrictionToExactSquaredEigenspace.original_same_dirac_has_real_eigenbasis_in_exact_squared_eigenspace
        H D K t.1 ht.1 ht.2.1 hDense hSelf (hSquareGraph t.1 ht.1)
    exact ⟨b, ev, fun j => (hEigen j).2⟩
  choose b ev hEigenData using hChoice
  let v : I → H := fun j => ((b j.1 j.2) : H)
  have hv : Orthonormal ℂ v := by
    refine ⟨?_, ?_⟩
    · rintro ⟨t, j⟩
      exact (b t).norm_eq_one j
    · rintro ⟨s, i⟩ ⟨t, j⟩ hDifferent
      by_cases hst : s = t
      · subst t
        have hij : i ≠ j := by
          intro h
          cases h
          exact hDifferent rfl
        exact (b s).orthonormal.inner_eq_zero hij
      · have hComplex : (s.1 : ℂ) ≠ (t.1 : ℂ) :=
          fun h => hst (Subtype.ext (Complex.ofReal_injective h))
        exact hOrth hComplex (b s i) (b t j)
  let W : Submodule ℂ H := Submodule.span ℂ (Set.range v)
  have hLocalSpan (t : T) : E t.1 ≤ W := by
    intro x hx
    let z : E t.1 := ⟨x, hx⟩
    have hBasisSpan : Submodule.span ℂ (Set.range (b t).toBasis) ≤ (W.comap (E t.1).subtype) := by
      apply Submodule.span_le.2
      rintro _ ⟨j, rfl⟩
      change v ⟨t, j⟩ ∈ W
      exact Submodule.subset_span ⟨⟨t, j⟩, rfl⟩
    have hz : z ∈ Submodule.span ℂ (Set.range (b t).toBasis) := (b t).toBasis.mem_span z
    exact hBasisSpan hz
  have hTotalSpan : (⨆ a : ℂ, EC a) ≤ W := by
    apply iSup_le
    intro a x hx
    by_cases hZero : x = 0
    · rw [hZero]
      exact W.zero_mem
    obtain ⟨t, hPos, hOne, rfl⟩ := hReal a x hZero hx
    have ht : Module.End.HasEigenvalue K.toLinearMap (t : ℂ) :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨hx, hZero⟩
    let level : T := ⟨t, hPos, hOne, ht⟩
    exact hLocalSpan level hx
  have hSpan : ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
    rw [← hDenseSpan]
    exact Submodule.topologicalClosure_mono hTotalSpan
  let B : HilbertBasis I ℂ H := HilbertBasis.mk hv hSpan
  have hB (j : I) : B j = v j := congrFun (HilbertBasis.coe_mk hv hSpan) j
  refine ⟨hICount, hAbove, B, fun j => ev j.1 j.2, ?_⟩
  intro j
  rw [hB j]
  exact ⟨Module.End.mem_eigenspace_iff.mp (b j.1 j.2).property,
    (hEigenData j.1 j.2).1, (hEigenData j.1 j.2).2⟩

end KnotHolonomy.ProofExecution20261113.SameDiracCompleteCountableHilbertEigenbasis

run_cmd Lean.logInfo "B464_SOURCE_EOF"
