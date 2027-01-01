import Registered896Orientation
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03 GG01 GG25Canonical
set_option allowUnsafeReducibility true in
attribute [local reducible] punctBox axisPlane axisBox fullDisk
 theorem coordinate896_dense_pullback
    (P:OpenPartialHomeomorph (Coord 4) (Coord 4))
    (A R:Set (Coord 4)) (oa:IsOpen A) (sub:A⊆P.source) (dense:Dense R) :
    A⊆closure {y | y∈A ∧ P y∈R} :=by
  intro y hy
  rw [mem_closure_iff]
  intro D oD yd
  have oi:IsOpen (P '' (A∩D)):=P.isOpen_image_of_subset_source (oa.inter oD)
    (inter_subset_left.trans sub)
  have ne:(P '' (A∩D)).Nonempty:=⟨P y,⟨y,⟨hy,yd⟩,rfl⟩⟩
  obtain ⟨z,hz,hR⟩:=dense.inter_open_nonempty _ oi ne
  obtain ⟨v,hv,rfl⟩:=hz
  exact ⟨v,hv.2,hv.1,hR⟩

theorem registered896_original_orientation
    {M N:Type*} [TopologicalSpace M] [TopologicalSpace N]
    {a:axisPlane} {r δ:ℝ} {hd:δ≤r} {U W:Set M}
    {E:punctBox (a:=a) (R:=r) ≃ₜ U} {F:punctBox (a:=a) (R:=δ) ≃ₜ W}
    {L:axisBox a δ→M} {K:M→N} {div:Set N}
    (inv:Original829InverseData hd U W E F L K div) (emb:IsOpenEmbedding (K ∘ L))
    (q₀:axisBox a δ) (s:axisBox a δ→Coord 4) (hs:IsOpenEmbedding s)
    (j:OpenPartialHomeomorph (Coord 4) N)
    (Fs Gs:Coord 4→Coord 4→ℝ) (A:Set (Coord 4)) :
    let P:=coordinate880Partial q₀ s hs (K ∘ L) emb j
    Four890PhysicalCoordinates j div P Fs Gs A (s q₀) →
    (∀y∈A,j (P y)∉div→0<(fderiv ℝ P y).det) →
    ContinuousOn (fun y=>(fderiv ℝ P y).det) A ∧
    (∀y∈A,(fderiv ℝ P.symm (P y)).det*(fderiv ℝ P y).det=1) ∧
    (∀y∈A,0<(fderiv ℝ P y).det ∧ 0<(fderiv ℝ P.symm (P y)).det) :=by
  intro P packet positive
  obtain ⟨R,_,dR,regular⟩:=registered890_same_chart_offaxis inv emb q₀ s hs j A
    packet.1 packet.2.2.1
  have dense:A⊆closure {y | y∈A ∧ j (P y)∉div}:=by
    intro y hy
    apply closure_mono (t:={y | y∈A ∧ j (P y)∉div}) _
      (coordinate896_dense_pullback P A R packet.1 packet.2.2.1 dR hy)
    intro z hz
    exact ⟨hz.1,regular (P z) ⟨⟨z,hz.1,rfl⟩,hz.2⟩⟩
  exact registered896_packet_orientation j div P Fs Gs A (s q₀) packet dense positive
#print axioms coordinate896_dense_pullback
#print axioms registered896_original_orientation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
