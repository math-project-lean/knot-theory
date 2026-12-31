import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section

namespace KnotHolonomy.ProofExecution20261113.SameDiracGraphExactHilbertSpectralDomain

universe u v

open Set
open Filter
open LinearMap
open Module
open Complex
open Submodule
open scoped BigOperators
open scoped Topology
open scoped ENNReal
open scoped InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1100000

private theorem square_summable_iff_lp {I : Type v} (a : I → ℂ) :
    Memℓp a 2 ↔ Summable (fun j : I => ‖a j‖ ^ 2) := by
  have hTwo : (2 : ℝ≥0∞).toReal = 2 := by simp
  have hPos : 0 < (2 : ℝ≥0∞).toReal := hTwo.symm ▸ zero_lt_two
  simpa only [hTwo, Real.rpow_two] using (memℓp_gen_iff (f := a) hPos)

run_cmd Lean.logInfo "B476_EXACT_L2_SEQUENCE_MEMBERSHIP"

theorem original_same_dirac_exact_hilbert_spectral_graph_and_domain :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (I : Type v) (D : H →ₗ.[ℂ] H) (b : HilbertBasis I ℂ H) (ev : I → ℝ),
      Dense (D.domain : Set H) → IsClosed (D.graph : Set (H × H)) → D.adjoint = D →
      (∀ j : I, (b j, (ev j : ℂ) • b j) ∈ D.graph) →
      (∀ x y : H, (x,y) ∈ D.graph ↔
        ∀ j : I, b.repr y j = (ev j : ℂ) * b.repr x j) ∧
      ∀ x : H, x ∈ D.domain ↔
        Summable (fun j : I => ‖(ev j : ℂ) * b.repr x j‖ ^ 2) := by
  intro H _ _ _ I D b ev hDense hClosed hSelf hEigen
  have hAdjointGraph : D.graph.adjoint = D.graph := by
    rw [← LinearPMap.adjoint_graph_eq_graph_adjoint (T := D) hDense, hSelf]
  have hGraph (x y : H) : (x,y) ∈ D.graph ↔
      ∀ j : I, b.repr y j = (ev j : ℂ) * b.repr x j := by
    constructor
    · intro hxy j
      have hxy' : (x,y) ∈ D.graph.adjoint := hAdjointGraph.symm ▸ hxy
      have hTest := (Submodule.mem_adjoint_iff D.graph (x,y)).1 hxy'
        (b j) ((ev j : ℂ) • b j) (hEigen j)
      calc
        b.repr y j = inner ℂ (b j) y := b.repr_apply_apply y j
        _ = inner ℂ ((ev j : ℂ) • b j) x := (sub_eq_zero.mp hTest).symm
        _ = starRingEnd ℂ (ev j : ℂ) * inner ℂ (b j) x :=
          inner_smul_left (b j) x (ev j : ℂ)
        _ = _ := congrArg₂ (fun c z : ℂ => c * z) (Complex.conj_ofReal (ev j))
          (b.repr_apply_apply x j).symm
    · intro hxy
      let X := fun s : Finset I => ∑ j ∈ s, b.repr x j • b j
      let Y := fun s : Finset I => ∑ j ∈ s, b.repr y j • b j
      have hX : Tendsto X atTop (𝓝 x) := b.hasSum_repr x
      have hY : Tendsto Y atTop (𝓝 y) := b.hasSum_repr y
      apply hClosed.mem_of_tendsto (hX.prodMk_nhds hY)
      apply Eventually.of_forall
      intro s
      change ((∑ j ∈ s, b.repr x j • b j), (∑ j ∈ s, b.repr y j • b j)) ∈ D.graph
      rw [prod_mk_sum]
      apply D.graph.sum_mem
      intro j _
      rw [hxy j]
      have hTerm := D.graph.smul_mem (b.repr x j) (hEigen j)
      change (b.repr x j • b j, b.repr x j • ((ev j : ℂ) • b j)) ∈ D.graph at hTerm
      rwa [smul_smul, mul_comm (b.repr x j) (ev j : ℂ)] at hTerm
  refine ⟨hGraph, ?_⟩
  intro x
  let a := fun j : I => (ev j : ℂ) * b.repr x j
  change x ∈ D.domain ↔ Summable (fun j : I => ‖a j‖ ^ 2)
  constructor
  · intro hx
    obtain ⟨y, hxy⟩ := (LinearPMap.mem_domain_iff (f := D)).1 hx
    have hCoefs : (fun j : I => b.repr y j) = a := funext ((hGraph x y).1 hxy)
    have hMem : Memℓp (fun j : I => b.repr y j) 2 := lp.memℓp (b.repr y)
    rw [hCoefs] at hMem
    exact (square_summable_iff_lp a).1 hMem
  · intro ha
    let z : lp (fun _ : I => ℂ) 2 := ⟨a, (square_summable_iff_lp a).2 ha⟩
    let y := b.repr.symm z
    have hCoefs (j : I) : b.repr y j = (ev j : ℂ) * b.repr x j :=
      congrArg (fun w : lp (fun _ : I => ℂ) 2 => w j) (b.repr.apply_symm_apply z)
    exact LinearPMap.mem_domain_of_mem_graph ((hGraph x y).2 hCoefs)

end KnotHolonomy.ProofExecution20261113.SameDiracGraphExactHilbertSpectralDomain

run_cmd Lean.logInfo "B476_SOURCE_EOF"
