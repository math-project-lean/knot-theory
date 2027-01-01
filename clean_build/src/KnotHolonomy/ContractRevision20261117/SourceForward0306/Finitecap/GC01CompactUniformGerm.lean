import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01UniformPositiveStay
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

theorem finite_positive_common_bound {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 < r i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ ≤ r i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert i s hi ih =>
      obtain ⟨δ,hδ,hδr⟩ := ih (fun j hj => hr j (Finset.mem_insert_of_mem hj))
      have hri := hr i (Finset.mem_insert_self i s)
      refine ⟨min (r i) δ,lt_min hri hδ,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with hji | hj
      · subst j
        exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (hδr j hj)

/-- Compactness converts genuinely parameter-uniform local positive germs
into ONE positive time on the whole compact set. Empty compact sets are
handled without an invented nonempty-cover premise. -/
theorem compact_uniform_positive_germ
    {A : Type*} [TopologicalSpace A] (S : Set A) (hS : IsCompact S)
    (P : A → ℝ → Prop)
    (hloc : ∀ a ∈ S, ∃ N : Set A, N ∈ nhdsWithin a S ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ N ∩ S, ∀ t ∈ Set.Ico 0 δ, P b t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ S, ∀ t ∈ Set.Ico 0 δ, P b t := by
  classical
  have hopen : ∀ a : S, ∃ U : Set A, IsOpen U ∧ a.val ∈ U ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ U ∩ S, ∀ t ∈ Set.Ico 0 δ, P b t := by
    intro a
    obtain ⟨N,hN,δ,hδ,hprop⟩ := hloc a.val a.property
    obtain ⟨V,hV,hVN⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hN
    obtain ⟨U,hUV,hU,haU⟩ := mem_nhds_iff.mp hV
    refine ⟨U,hU,haU,δ,hδ,?_⟩
    intro b hb t ht
    exact hprop b ⟨hVN ⟨hUV hb.1,hb.2⟩,hb.2⟩ t ht
  choose U hU haU r hr hprop using hopen
  obtain ⟨s,hs⟩ := hS.elim_finite_subcover U hU (by
    intro a ha
    exact Set.mem_iUnion.mpr ⟨⟨a,ha⟩,haU ⟨a,ha⟩⟩)
  obtain ⟨δ,hδ,hδr⟩ := finite_positive_common_bound s r (fun i _ => hr i)
  refine ⟨δ,hδ,?_⟩
  intro b hb t ht
  rcases Set.mem_iUnion.mp (hs hb) with ⟨i,hi⟩
  rcases Set.mem_iUnion.mp hi with ⟨his,hbU⟩
  exact hprop i b ⟨hbU,hb⟩ t ⟨ht.1,lt_of_lt_of_le ht.2 (hδr i his)⟩

#print axioms finite_positive_common_bound
#print axioms compact_uniform_positive_germ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
