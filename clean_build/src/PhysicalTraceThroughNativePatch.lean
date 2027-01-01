import NativeOpenTraceReadback
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Filter Topology UniformSpace
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u v w t a
variable {R:Type u} {Y:Type v} {X:Type w} {W:Type t} {Y':Type a} [TopologicalSpace Y] [TopologicalSpace W] [TopologicalSpace Y']
def LiteralPhysicalCompletionReadback (D:EMetricSpace X) (q:R→Y) (r:R→X) (val:X→W) (p:Y→W) (O:Set Y):Prop:=
  letI:=D
  ∃ F:O→Completion X, Continuous F ∧ (∀a:R,∀h:q a∈O,F ⟨q a,h⟩=(r a:Completion X)) ∧
    ∀ y:O,Tendsto (fun z:X=>(z:Completion X)) (comap val (𝓝 (p y.val))) (𝓝 (F y))

theorem physicalTraceThroughNativePatch (D:EMetricSpace X) (q:R→Y) (r:R→X) (val:X→W)
    (p:Y→W) (ip:IsOpenEmbedding p) (j:Y→Y') (cj:Continuous j)
    (cover:∀y:Y,∀z:X,p y=val z → ∃a:R,q a=y ∧ r a=z) (O:Set Y) (oo:IsOpen O)
    (prev:ContinuousPhysicalTrace D (j ∘ q) r (j '' O)) :
    LiteralPhysicalCompletionReadback D q r val p O := by
  letI := D
  obtain ⟨H,⟨ch,agree⟩,_⟩:=prev
  let toImage:O→(j '' O):=fun y=>⟨j y.val,y.val,y.property,rfl⟩
  let F:=H ∘ toImage
  have cf:Continuous F:=ch.comp ((cj.comp continuous_subtype_val).subtype_mk _)
  have ag:∀a:R,∀h:q a∈O,F ⟨q a,h⟩=(r a:Completion X):=fun a h=>agree a ⟨q a,h,rfl⟩
  exact ⟨F,cf,ag,originalOpenTraceReadback q r val (fun z:X=>(z:Completion X)) p ip cover O oo F cf ag⟩
#print axioms physicalTraceThroughNativePatch
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
