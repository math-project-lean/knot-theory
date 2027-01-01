import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG02ActualLogLocalHomeomorph
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
open GC02 GC03 GC04 GC05 GC06 GC07
variable {m : ℕ} {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y] [FiniteDimensional ℝ E] [CompactSpace Y] [T2Space Y]
    {G : FibreTensor (M:=Y) I} {F M collar : Set Y} {height : Y → ℝ}
variable (Z : GC07Data I m G F M collar height)
    (sm : ChartSmoothTensorOn I G univ) (sym : ∀ q u v, G q u v = G q v u) (pos : ∀ q v, v ≠ 0 → 0 < G q v v)
include sm sym pos in
theorem chosen_phase_open_continuous : Continuous (chosenWindowPhase Z) ∧ IsOpenMap (chosenWindowPhase Z) := by
  have loc (q : diagonalWindow Z) : ∃ U : Set (diagonalWindow Z), IsOpen U ∧ q ∈ U ∧
      ∃ L : OpenPartialHomeomorph (Y × Y) (TangentBundle I Y), ∀ z ∈ U, z.val ∈ L.source ∧ L z.val = chosenWindowPhase Z z := by
    obtain ⟨i,hh⟩ := mem_iUnion.mp q.property
    obtain ⟨_,hm⟩ := mem_iUnion.mp hh
    obtain ⟨L,hl⟩ := chosen_phase_local_chart Z sm sym pos i
    exact ⟨Subtype.val ⁻¹' (Z.ball i ×ˢ Z.ball i),((Z.open_ball i).prod (Z.open_ball i)).preimage continuous_subtype_val,hm,L,fun z hz => hl z hz.1 hz.2⟩
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro q
    obtain ⟨U,ou,hq,L,law⟩ := loc q
    apply ((L.continuousAt ((law q hq).1)).comp continuous_subtype_val.continuousAt).congr_of_eventuallyEq
    filter_upwards [ou.mem_nhds hq] with z hz
    exact (law z hz).2.symm
  · intro S os
    apply isOpen_iff_forall_mem_open.mpr
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨U,ou,qu,L,law⟩ := loc q
    let A := (Subtype.val : diagonalWindow Z → Y × Y) '' (S ∩ U)
    have oa : IsOpen A := (diagonalWindow_open Z).isOpenEmbedding_subtypeVal.isOpenMap _ (os.inter ou)
    have sub : A ⊆ L.source := by rintro _ ⟨z,hz,rfl⟩; exact (law z hz.2).1
    refine ⟨L '' A,?_,L.isOpen_image_of_subset_source oa sub,?_⟩
    · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩; exact ⟨z,hz.1,(law z hz.2).2.symm⟩
    · exact ⟨q.val,⟨q,⟨hq,qu⟩,rfl⟩,(law q qu).2⟩
include sm sym pos in
theorem global_open_phase_embedding (hF : IsCompact F) :
    ∃ U : Set (diagonalWindow Z), IsOpen U ∧ range (diagSection Z) ⊆ U ∧
      Topology.IsOpenEmbedding (fun q : U => chosenWindowPhase Z q.val) := by
  obtain ⟨U,ou,hu,inj⟩ := actual_compact_phase_shrink Z sm sym pos hF
  obtain ⟨c,o⟩ := chosen_phase_open_continuous Z sm sym pos
  exact ⟨U,ou,hu,Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (c.comp continuous_subtype_val) (fun a b eq => Subtype.ext (inj a.property b.property eq))
    (o.comp ou.isOpenEmbedding_subtypeVal.isOpenMap)⟩
#print axioms global_open_phase_embedding
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
