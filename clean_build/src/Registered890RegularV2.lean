import Registered890Gate
noncomputable section
set_option autoImplicit false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03 GG01 GG25Canonical
set_option allowUnsafeReducibility true in
attribute [local reducible] punctBox axisPlane axisBox fullDisk
theorem registered890_same_chart_offaxis
    {M N:Type*} [TopologicalSpace M] [TopologicalSpace N]
    {a:axisPlane} {r δ:ℝ} {hd:δ≤r} {U W:Set M}
    {E:punctBox (a:=a) (R:=r) ≃ₜ U} {F:punctBox (a:=a) (R:=δ) ≃ₜ W}
    {L:axisBox a δ→M} {K:M→N} {div:Set N}
    (inv:Original829InverseData hd U W E F L K div) (emb:IsOpenEmbedding (K ∘ L))
    (q₀:axisBox a δ) (s:axisBox a δ→Coord 4) (hs:IsOpenEmbedding s)
    (j:OpenPartialHomeomorph (Coord 4) N)
    (A:Set (Coord 4)) (oA:IsOpen A) (sA:A⊆(coordinate880Partial q₀ s hs (K ∘ L) emb j).source):
    let P:=coordinate880Partial q₀ s hs (K ∘ L) emb j
    ∃R:Set (Coord 4),IsOpen R ∧ Dense R ∧ ∀x∈P '' A ∩ R, j x∉div := by
  intro P
  let V:=P '' A
  have ov:IsOpen V:=P.isOpen_image_of_subset_source oA sA
  have vtar:V⊆P.target:=by rintro _ ⟨z,hz,rfl⟩;exact P.map_source (sA hz)
  have js:V⊆j.source:=fun y hy=>((coordinate880_target_iff q₀ s hs (K ∘ L) emb j y).1 (vtar hy)).1
  have map:MapsTo j V (range (K ∘ L)):=fun y hy=>((coordinate880_target_iff q₀ s hs (K ∘ L) emb j y).1 (vtar hy)).2
  exact ⟨_,registered871_chart_global_regular inv emb j V ov (j.continuousOn.mono js) map
    (fun D oD=>j.isOpen_image_of_subset_source (ov.inter oD) (inter_subset_left.trans js))⟩
#print axioms registered890_same_chart_offaxis
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
