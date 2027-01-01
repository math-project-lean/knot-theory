import PatchIndex036
import TopTest036
import GridTests036
import TraceTerms036
import JoinedCells036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff
namespace Knot036.Chains
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative

variable {M : Type} [TopologicalSpace M] {N : NativeAtlasData M} {n : ℕ}

theorem empty_cap (N : NativeAtlasData M) (n : ℕ) : capOk N ∅ n := by
  intro c hc _
  have hz : c = 0 := by
    apply (weights M n).injective
    rw [map_zero]
    apply Finsupp.ext
    intro s
    by_contra h
    have hne : weights M n c s ≠ 0 := h
    have h₀ := (onSet_iff _ _).mp hc s hne
    exact h₀ (Classical.arbitrary _)
  exact ⟨0, (onSet _ _).zero_mem, by rw [hz,map_zero,sub_zero]; exact (lifted _ _).zero_mem⟩

theorem open_comparison [T2Space M] (N : NativeAtlasData M)
    (loc : ∀ W, IsOpen W → ∀ p ∈ W, ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ W ∧
      ∀ j, capOk N V (j+1)) (n : ℕ) :
    ∀ W, IsOpen W → capOk N W n := by
  classical
  induction n with
  | zero =>
    intro W hw c _ _
    exact ⟨0,(onSet _ _).zero_mem,by rw [map_zero,sub_zero]; exact native_vertex N c⟩
  | succ n ih =>
    intro W hw
    choose V hV hp hs hh using (fun p : W => loc W hw p.val p.property)
    intro c hc hb
    obtain ⟨K,hK,hW,hcK⟩ := compact_carrier W c hc
    have hCV : K ⊆ ⋃ p, V p := fun y hy => mem_iUnion.mpr ⟨⟨y,hW hy⟩,hp _⟩
    obtain ⟨l,hl⟩ := hK.elim_finite_subcover V hV hCV
    have hf (r : Finset W) : capOk N (⋃ p ∈ r, V p) (n+1) := by
      induction r using Finset.induction_on with
      | empty =>
          simpa only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty] using empty_cap N (n+1)
      | @insert i r _ hr =>
          have ho : IsOpen (⋃ j ∈ r, V j) := isOpen_iUnion fun j => isOpen_iUnion fun _ => hV j
          rw [Finset.set_biUnion_insert]
          exact cap_join (hV i) ho (hh i n) hr (ih _ ((hV i).inter ho))
    obtain ⟨b,hb',he⟩ := hf l c (onSet_mono hl hcK) hb
    have hm : (⋃ p ∈ l, V p) ⊆ W := iUnion₂_subset fun p _ => hs p
    exact ⟨b,onSet_mono hm hb',he⟩

#print axioms empty_cap
#print axioms open_comparison
end Knot036.Chains
end
