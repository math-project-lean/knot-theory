import OriginalR013BothContinuousAttachmentTraces
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology UniformSpace
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u v w t a
variable {R:Type u} {Y:Type v} {X:Type w} {W:Type t} {Z:Type a} [TopologicalSpace Y] [TopologicalSpace W] [TopologicalSpace Z]
theorem originalOpenTraceReadback (q:R→Y) (r:R→X) (val:X→W) (f:X→Z) (p:Y→W) (ip:IsOpenEmbedding p)
    (cover:∀y:Y,∀z:X,p y=val z → ∃a:R,q a=y ∧ r a=z) (O:Set Y) (oo:IsOpen O)
    (F:O→Z) (cf:Continuous F) (agree:∀u:R,∀h:q u∈O,F ⟨q u,h⟩=f (r u)) (y:O) :
    Tendsto f (comap val (𝓝 (p y.val))) (𝓝 (F y)) := by
  apply tendsto_nhds.mpr
  intro V ov fy
  let K:Set Y:=Subtype.val '' (F ⁻¹' V)
  have ok:IsOpen K:=oo.isOpenEmbedding_subtypeVal.isOpenMap _ (ov.preimage cf)
  have yk:y.val∈K:=⟨y,fy,rfl⟩
  have mem:val ⁻¹' (p '' K)∈comap val (𝓝 (p y.val)):=preimage_mem_comap ((ip.isOpenMap _ ok).mem_nhds ⟨y.val,yk,rfl⟩)
  filter_upwards [mem] with z hz
  obtain ⟨_,⟨a,ka,rfl⟩,eq⟩:=hz
  obtain ⟨u,qu,ru⟩:=cover a.val z eq
  have h:q u∈O:=qu ▸ a.property
  have hF:F ⟨q u,h⟩=F a:=congrArg F (Subtype.ext qu)
  change f z∈V
  rw [←ru,←agree u h,hF]
  exact ka
#print axioms originalOpenTraceReadback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
