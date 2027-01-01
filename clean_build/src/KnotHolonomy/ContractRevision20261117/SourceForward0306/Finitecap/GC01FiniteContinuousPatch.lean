import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CompactClosedShrinking
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Explicit choice-and-overlap patching on a finite open cover. Closed
pieces can overlap: the actual equality on those overlaps makes the selected
map agree with EVERY local map and makes it jointly continuous. -/
theorem finite_continuous_flow_patch {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (S : Set X) (t : Finset ι) (V L : ι → Set X) (a : ℝ)
    (f : ι → X × ℝ → Y) (fallback : X × ℝ → Y)
    (hV : ∀ i, IsOpen (V i)) (hVL : ∀ i, V i ⊆ L i)
    (hcover : S ⊆ ⋃ i ∈ t, V i)
    (hc : ∀ i ∈ t, ContinuousOn (f i) ((S ∩ L i) ×ˢ Set.Ico 0 a))
    (heq : ∀ i ∈ t, ∀ j ∈ t, ∀ b ∈ S ∩ L i ∩ L j, ∀ s ∈ Set.Ico 0 a,
      f i (b,s) = f j (b,s)) :
    ∃ γ : X × ℝ → Y, ContinuousOn γ (S ×ˢ Set.Ico 0 a) ∧
      ∀ i ∈ t, ∀ b ∈ S ∩ L i, ∀ s ∈ Set.Ico 0 a, γ (b,s) = f i (b,s) := by
  classical
  have hchoice (b : S) : ∃ i, i ∈ t ∧ b.val ∈ V i := by
    rcases mem_iUnion.mp (hcover b.property) with ⟨i,hi⟩
    rcases mem_iUnion.mp hi with ⟨hit,hbi⟩
    exact ⟨i,hit,hbi⟩
  choose idx hidx hbase using hchoice
  let γ : X × ℝ → Y := fun z => if hb : z.1 ∈ S then f (idx ⟨z.1,hb⟩) z else fallback z
  have hread : ∀ i ∈ t, ∀ b ∈ S ∩ L i, ∀ s ∈ Set.Ico 0 a,
      γ (b,s) = f i (b,s) := by
    intro i hi b hb s hs
    simp only [γ,dif_pos hb.1]
    exact heq (idx ⟨b,hb.1⟩) (hidx ⟨b,hb.1⟩) i hi b
      ⟨⟨hb.1,hVL _ (hbase ⟨b,hb.1⟩)⟩,hb.2⟩ s hs
  refine ⟨γ,?_,hread⟩
  intro z hz
  let i := idx ⟨z.1,hz.1⟩
  have hi : i ∈ t := hidx ⟨z.1,hz.1⟩
  have hzV : z.1 ∈ V i := hbase ⟨z.1,hz.1⟩
  have hVN : {w : X × ℝ | w.1 ∈ V i} ∈ nhds z :=
    ((hV i).preimage continuous_fst).mem_nhds hzV
  have hlocal : ((S ∩ L i) ×ˢ Set.Ico 0 a) ∈ nhdsWithin z (S ×ˢ Set.Ico 0 a) := by
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    refine ⟨{w : X × ℝ | w.1 ∈ V i},hVN,?_⟩
    intro w hw
    exact ⟨⟨hw.2.1,hVL i hw.1⟩,hw.2.2⟩
  have hci : ContinuousWithinAt (f i) (S ×ˢ Set.Ico 0 a) z :=
    (hc i hi z ⟨⟨hz.1,hVL i hzV⟩,hz.2⟩).mono_of_mem_nhdsWithin hlocal
  apply hci.congr_of_eventuallyEq _ (hread i hi z.1 ⟨hz.1,hVL i hzV⟩ z.2 hz.2)
  filter_upwards [hlocal] with w hw
  exact hread i hi w.1 hw.1 w.2 hw.2

#print axioms finite_continuous_flow_patch
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
