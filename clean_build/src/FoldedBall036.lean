import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20ScalarExtension
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Common.CommonSchema0

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory.Limits
open scoped Topology ContDiff
namespace Knot036.Chains
open KnotHolonomy.ContractRevision20261117.SourceForward0306

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M}

def isLinearAtlas (N : NativeAtlasData M) : Prop :=
  ∀ i k, ∃ T : N.Model →L[ℝ] N.Model, EqOn (N.deck i k) T (N.domain i)

theorem folded_ball (L : isLinearAtlas N) (i : N.Chart) (a : N.Model)
    (ha : a ∈ N.domain i) (U : Set N.Model) (hu : IsOpen U) (hm : a ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball a r ⊆ N.domain i ∩ U ∧
      ∀ x ∈ Metric.ball a r, ∀ y ∈ Metric.ball a r,
        N.projection i x = N.projection i y → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        N.projection i ((1 - t) • x + t • a) =
          N.projection i ((1 - t) • y + t • a) := by
  classical
  letI : NeZero (N.order i) := ⟨(N.order_pos i).ne'⟩
  have hLinear : ∀ k : ZMod (N.order i), ∃ T : N.Model →L[ℝ] N.Model,
      EqOn (N.deck i k) T (N.domain i) := L i
  choose T hT using hLinear
  have hLocal (k : ZMod (N.order i)) :
      ∃ V : Set N.Model, IsOpen V ∧ a ∈ V ∧
        ∀ x ∈ V, ∀ y ∈ V, T k x = y → T k a = a := by
    by_cases hFix : T k a = a
    · exact ⟨univ, isOpen_univ, mem_univ a, fun _ _ _ _ _ => hFix⟩
    · obtain ⟨P, Q, hP, hQ, haP, haQ, hSep⟩ := t2_separation hFix
      let V : Set N.Model := (T k) ⁻¹' P ∩ Q
      refine ⟨V, (hP.preimage (T k).continuous).inter hQ, ⟨haP, haQ⟩, ?_⟩
      intro x hx y hy hxy
      have hLeft : T k x ∈ P := hx.1
      have hRight : T k x ∈ Q := hxy.symm ▸ hy.2
      exact (Set.disjoint_left.mp hSep hLeft hRight).elim
  choose V hV haV hRead using hLocal
  let W : Set N.Model := (N.domain i ∩ U) ∩ (⋂ k, V k)
  have hW : IsOpen W := ((N.domain_open i).inter hu).inter (isOpen_iInter_of_finite hV)
  have haW : a ∈ W := ⟨⟨ha, hm⟩, mem_iInter.mpr haV⟩
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds haW)
  have hDomain : Metric.ball a r ⊆ N.domain i ∩ U := fun _ hx => (hBall hx).1
  refine ⟨r, hr, hDomain, ?_⟩
  intro x hx y hy hxy t ht0 ht1
  obtain ⟨k, hk⟩ := (N.projection_fibres i x y (hDomain hx).1 (hDomain hy).1).mp hxy
  have hxk : T k x = y := (hT k (hDomain hx).1).symm.trans hk
  have hxV : x ∈ V k := mem_iInter.mp (hBall hx).2 k
  have hyV : y ∈ V k := mem_iInter.mp (hBall hy).2 k
  have haFixed : T k a = a := hRead k x hxV y hyV hxk
  have hContract : (1 - t) • x + t • a ∈ N.domain i := by
    have hb : (1 - t) • x + t • a ∈ Metric.ball a r :=
      convex_ball a r hx (Metric.mem_ball_self hr) (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    exact (hDomain hb).1
  have hDeck : N.deck i k ((1 - t) • x + t • a) = (1 - t) • y + t • a := by
    rw [hT k hContract, map_add, map_smul, map_smul, hxk, haFixed]
  calc
    N.projection i ((1 - t) • x + t • a) =
        N.projection i (N.deck i k ((1 - t) • x + t • a)) :=
      (N.deck_projection i k _ hContract).symm
    _ = N.projection i ((1 - t) • y + t • a) := congrArg (N.projection i) hDeck

#print axioms isLinearAtlas
#print axioms folded_ball

end Knot036.Chains
end
