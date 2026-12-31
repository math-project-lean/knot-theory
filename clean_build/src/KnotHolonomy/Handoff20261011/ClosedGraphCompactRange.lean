import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Tactic

/-!
# A compact graph inclusion gives an actual gap and closed output range

The graph keeps its original product maximum norm and its first values keep
their original Hilbert norm. A normalized sequence, compactness of the first
projection and closedness of the relation prove the estimate on the orthogonal
complement of the actual value kernel. Orthogonal projection in the original
Hilbert space then gives a closed range, without assuming a gap or a solution.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open Set Function Filter Topology
open scoped InnerProductSpace

namespace KnotHolonomy.Handoff20261011.ClosedGraphCompactRange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The literal first projection from the closed relation, with its existing graph norm. -/
def closedGraphValue (G : ClosedSubmodule ℝ (E × E)) : G →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E E).comp G.toSubmodule.subtypeL

/-- The literal output projection from that same relation. -/
def closedGraphOutput (G : ClosedSubmodule ℝ (E × E)) : G →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ E E).comp G.toSubmodule.subtypeL

/-- Kernel values live in the original Hilbert space, not in a renormed first domain. -/
def closedGraphValueKernel (G : ClosedSubmodule ℝ (E × E)) : ClosedSubmodule ℝ E :=
  G.comap (ContinuousLinearMap.inl ℝ E E)

/-- Compact inclusion and a closed graph force a value-norm estimate off the actual kernel. -/
theorem closedGraph_orthogonal_coercive (G : ClosedSubmodule ℝ (E × E))
    (hc : IsCompactOperator (closedGraphValue G)) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : G,
      g.val.1 ∈ (closedGraphValueKernel G).toSubmoduleᗮ →
      ‖g.val.1‖ ≤ C * ‖g.val.2‖ := by
  classical
  by_contra hgap
  push_neg at hgap
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ g : G,
      ‖g.val.1‖ = 1 ∧ g.val.1 ∈ (closedGraphValueKernel G).toSubmoduleᗮ ∧
      ‖g.val.2‖ < ε := by
    intro ε hε
    obtain ⟨g, hgo, hg⟩ := hgap ε⁻¹ (inv_pos.mpr hε)
    have hgpos : 0 < ‖g.val.1‖ :=
      lt_of_le_of_lt (mul_nonneg (inv_nonneg.mpr hε.le) (norm_nonneg _)) hg
    have hgne : ‖g.val.1‖ ≠ 0 := ne_of_gt hgpos
    refine ⟨‖g.val.1‖⁻¹ • g, ?_, ?_, ?_⟩
    · change ‖‖g.val.1‖⁻¹ • g.val.1‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hgpos), inv_mul_cancel₀ hgne]
    · exact ((closedGraphValueKernel G).toSubmoduleᗮ).smul_mem _ hgo
    · change ‖‖g.val.1‖⁻¹ • g.val.2‖ < ε
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hgpos)]
      have hscaled : ‖g.val.2‖ < ε * ‖g.val.1‖ := by
        have ht := mul_lt_mul_of_pos_left hg hε
        simpa only [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hε), one_mul] using ht
      calc
        ‖g.val.1‖⁻¹ * ‖g.val.2‖ < ‖g.val.1‖⁻¹ * (ε * ‖g.val.1‖) :=
          mul_lt_mul_of_pos_left hscaled (inv_pos.mpr hgpos)
        _ = ε := by rw [mul_left_comm, inv_mul_cancel₀ hgne, mul_one]
  obtain ⟨φ, hφanti, hφpos, hφ⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hx (n : ℕ) : ∃ g : G,
      ‖g.val.1‖ = 1 ∧ g.val.1 ∈ (closedGraphValueKernel G).toSubmoduleᗮ ∧
      ‖g.val.2‖ < φ n := hsmall (φ n) (hφpos n)
  choose x hxnorm hxortho hxout using hx
  have hxbound (n : ℕ) : ‖x n‖ ≤ max 1 (φ 0) := by
    change max ‖(x n).val.1‖ ‖(x n).val.2‖ ≤ max 1 (φ 0)
    rw [hxnorm n]
    exact max_le_max le_rfl ((hxout n).le.trans (hφanti.antitone (Nat.zero_le n)))
  have hxzero : Tendsto (fun n => (x n).val.2) atTop (𝓝 (0 : E)) :=
    squeeze_zero_norm (fun n => (hxout n).le) hφ
  obtain ⟨S, hS, hScover⟩ := hc.image_closedBall_subset_compact (max 1 (φ 0))
  obtain ⟨u, _huS, ψ, hψ, hlimit⟩ := hS.tendsto_subseq
    (x := fun n => (x n).val.1)
    (fun n => hScover ⟨x n, by simpa using hxbound n, rfl⟩)
  have hukernel : u ∈ closedGraphValueKernel G := by
    change (u, (0 : E)) ∈ G
    exact G.isClosed.mem_of_tendsto
      (hlimit.prodMk_nhds (hxzero.comp hψ.tendsto_atTop))
      (Filter.Eventually.of_forall (fun n => (x (ψ n)).property))
  have huortho : u ∈ (closedGraphValueKernel G).toSubmoduleᗮ :=
    (Submodule.isClosed_orthogonal _).mem_of_tendsto hlimit
      (Filter.Eventually.of_forall (fun n => hxortho (ψ n)))
  have hunorm : ‖u‖ = 1 := by
    apply tendsto_nhds_unique hlimit.norm
    simpa only [Function.comp_def, hxnorm] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  have huzero : u = 0 := inner_self_eq_zero.mp (huortho u hukernel)
  exact zero_ne_one (by simpa only [huzero, norm_zero] using hunorm)

/-- Subtracting the actual kernel projection stays in the original graph; the resulting
output map is bounded below on a complete closed subgraph, so its full output range is closed. -/
theorem closedGraph_output_range_isClosed [CompleteSpace E]
    (G : ClosedSubmodule ℝ (E × E)) (hc : IsCompactOperator (closedGraphValue G)) :
    IsClosed (Set.range (closedGraphOutput G)) := by
  obtain ⟨C, hC, hbound⟩ := closedGraph_orthogonal_coercive G hc
  let P : ClosedSubmodule ℝ (E × E) := G ⊓
    (⟨(closedGraphValueKernel G).toSubmoduleᗮ, Submodule.isClosed_orthogonal _⟩ :
      ClosedSubmodule ℝ E).comap (ContinuousLinearMap.fst ℝ E E)
  let S : P →L[ℝ] E := closedGraphOutput P
  let D : NNReal := ⟨max C 1, le_trans zero_le_one (le_max_right C 1)⟩
  have hanti : AntilipschitzWith D S := S.antilipschitz_of_bound (fun g => by
    change max ‖g.val.1‖ ‖g.val.2‖ ≤ max C 1 * ‖g.val.2‖
    apply max_le
    · exact (hbound ⟨g.val, g.property.1⟩ g.property.2).trans
        (mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _))
    · simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right (le_max_right C 1) (norm_nonneg g.val.2)))
  have hrange : Set.range S = Set.range (closedGraphOutput G) := by
    ext y
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨⟨g.val, g.property.1⟩, rfl⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨k, hk, horth⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal
        (K := (closedGraphValueKernel G).toSubmodule) g.val.1
      have hsub : (g.val.1 - k, g.val.2) ∈ G := by
        have hkg : (k, (0 : E)) ∈ G := hk
        have ht := G.toSubmodule.sub_mem g.property hkg
        change (g.val.1 - k, g.val.2 - 0) ∈ G at ht
        simpa only [sub_zero] using ht
      exact ⟨⟨(g.val.1 - k, g.val.2), hsub, horth⟩, rfl⟩
  rw [← hrange]
  exact hanti.isClosed_range S.uniformContinuous

end KnotHolonomy.Handoff20261011.ClosedGraphCompactRange
