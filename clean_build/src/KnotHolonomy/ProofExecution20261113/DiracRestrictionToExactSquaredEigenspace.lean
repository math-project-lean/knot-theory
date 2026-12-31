import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Spectrum

noncomputable section

namespace KnotHolonomy.ProofExecution20261113.DiracRestrictionToExactSquaredEigenspace

universe u

open Set
open Submodule
open LinearMap
open Module
open Complex
open scoped Topology
open scoped InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 700000

run_cmd Lean.logInfo "B460_EXACT_SQUARED_EIGENSPACE_INPUT"

theorem original_same_dirac_has_real_eigenbasis_in_exact_squared_eigenspace :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (D : H →ₗ.[ℂ] H) (K : H →L[ℂ] H) (t : ℝ),
      0 < t → t ≤ 1 → Dense (D.domain : Set H) → D.adjoint = D →
      let E := Module.End.eigenspace K.toLinearMap (t : ℂ);
      let c : ℂ := (t : ℂ)⁻¹ - 1;
      ∀ [FiniteDimensional ℂ E],
        (∀ v : H, v ∈ E ↔ ∃ w : H, (v, w) ∈ D.graph ∧ (w, c • v) ∈ D.graph) →
        ∃ T : E →ₗ[ℂ] E,
          (∀ x : E, ((x : H), (T x : H)) ∈ D.graph) ∧
          T.IsSymmetric ∧ T.comp T = c • (LinearMap.id : E →ₗ[ℂ] E) ∧
          ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E)
            («λ» : Fin (Module.finrank ℂ E) → ℝ),
            ∀ j, T (b j) = («λ» j : ℂ) • b j ∧
              ((b j : H), («λ» j : ℂ) • (b j : H)) ∈ D.graph ∧
              («λ» j) ^ 2 = t⁻¹ - 1 := by
  intro H _ _ _ D K t _ht _htOne hDense hSelf
  dsimp only
  intro _ hExact
  let E := Module.End.eigenspace K.toLinearMap (t : ℂ)
  let c : ℂ := (t : ℂ)⁻¹ - 1
  have hInclusion : E ≤ D.domain := by
    intro v hv
    obtain ⟨w, hw, _⟩ := (hExact v).1 hv
    exact LinearPMap.mem_domain_of_mem_graph hw
  let U : E →ₗ[ℂ] H := D.toFun.comp (Submodule.inclusion hInclusion)
  have hFirst (x : E) : ((x : H), U x) ∈ D.graph :=
    D.mem_graph (Submodule.inclusion hInclusion x)
  have hSecond (x : E) : (U x, c • (x : H)) ∈ D.graph := by
    obtain ⟨w, hw, hwNext⟩ := (hExact (x : H)).1 x.property
    have hOutput : w = U x := D.mem_graph_snd_inj hw (hFirst x) rfl
    rwa [hOutput] at hwNext
  have hPreserved (x : E) : U x ∈ E := by
    apply (hExact (U x)).2
    exact ⟨c • (x : H), hSecond x, D.graph.smul_mem c (hFirst x)⟩
  let T : E →ₗ[ℂ] E := LinearMap.codRestrict E U hPreserved
  have hGraph (x : E) : ((x : H), (T x : H)) ∈ D.graph := hFirst x
  have hAdjointGraph : D.graph.adjoint = D.graph := by
    rw [← LinearPMap.adjoint_graph_eq_graph_adjoint (T := D) hDense, hSelf]
  have hSym : T.IsSymmetric := by
    intro x y
    have hy : ((y : H), (T y : H)) ∈ D.graph.adjoint := by
      rw [hAdjointGraph]
      exact hGraph y
    have h := (Submodule.mem_adjoint_iff D.graph ((y : H), (T y : H))).1 hy
      (x : H) (T x : H) (hGraph x)
    exact sub_eq_zero.mp h
  have hSquare : T.comp T = c • (LinearMap.id : E →ₗ[ℂ] E) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact D.mem_graph_snd_inj (hGraph (T x)) (hSecond x) rfl
  let b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E := hSym.eigenvectorBasis rfl
  let eval : Fin (Module.finrank ℂ E) → ℝ := hSym.eigenvalues rfl
  refine ⟨T, hGraph, hSym, hSquare, b, eval, ?_⟩
  intro j
  have hEval : T (b j) = (eval j : ℂ) • b j := hSym.apply_eigenvectorBasis rfl j
  have hNative : ((b j : H), (eval j : ℂ) • (b j : H)) ∈ D.graph := by
    have hj := hGraph (b j)
    rw [hEval] at hj
    exact hj
  refine ⟨hEval, hNative, ?_⟩
  have hTwice : T (T (b j)) = c • b j :=
    congrArg (fun L : E →ₗ[ℂ] E => L (b j)) hSquare
  have hScalarAction : ((eval j : ℂ) ^ 2) • b j = c • b j := by
    calc
      _ = T (T (b j)) := by rw [hEval, map_smul, hEval, smul_smul, pow_two]
      _ = _ := hTwice
  have hScalar : (eval j : ℂ) ^ 2 = c :=
    smul_left_injective ℂ (b.orthonormal.ne_zero j) hScalarAction
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_one, c] using hScalar

end KnotHolonomy.ProofExecution20261113.DiracRestrictionToExactSquaredEigenspace

run_cmd Lean.logInfo "B460_SOURCE_EOF"
