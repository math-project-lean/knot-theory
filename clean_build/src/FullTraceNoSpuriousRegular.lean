import CompletionLimitOriginalPoint
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Filter Topology UniformSpace
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u v w t
variable {R:Type u} {Y:Type v} {X:Type w} {W:Type t} [TopologicalSpace Y] [TopologicalSpace W]
def ExactRegularTraceFibre (A:EMetricSpace X) (q:R→Y) (r:R→X) (val:X→W) (p:Y→W) (O:Set Y):Prop:=
  letI:=A
  ∃ T:O→Completion X,Continuous T ∧
    (∀a:R,∀h:q a∈O,T ⟨q a,h⟩=(r a:Completion X)) ∧
    (∀y:O,Tendsto (fun z:X=>(z:Completion X)) (comap val (𝓝 (p y.val))) (𝓝 (T y))) ∧
    (∀y:O,∀z:X,T y=(z:Completion X) ↔ p y.val=val z) ∧
    ∀y:O,p y.val∉range val → T y∉range (fun z:X=>(z:Completion X))

theorem fullTrace_noSpuriousRegular [Xtop:TopologicalSpace X] [T2Space W]
    (A:EMetricSpace X) (ht:A.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=Xtop)
    (q:R→Y) (r:R→X) (val:X→W) (cv:Continuous val) (p:Y→W) (O:Set Y)
    (nonbot:∀w:W,(comap val (𝓝 w)).NeBot) (fib:∀y z,p y=val z → ∃a:R,q a=y ∧ r a=z)
    (old:LiteralPhysicalCompletionReadback A q r val p O):ExactRegularTraceFibre A q r val p O := by
  letI:=A
  obtain ⟨T,ct,ag,tr⟩:=old
  have eq:∀y:O,∀z:X,T y=(z:Completion X) ↔ p y.val=val z:=by
    intro y z
    constructor
    · intro e
      have lim:=tr y
      rw [e] at lim
      exact (compatible_completion_limit_original_point A ht val cv (p y.val) (nonbot _) z lim).symm
    · intro e
      obtain ⟨a,ay,az⟩:=fib _ _ e
      have h:q a∈O:=ay ▸ y.property
      have aeq:(⟨q a,h⟩:O)=y:=Subtype.ext ay
      rw [←aeq,ag a h,az]
  refine ⟨T,ct,ag,tr,eq,?_⟩
  rintro y h ⟨z,ze⟩
  exact h ⟨z,((eq y z).mp ze.symm).symm⟩
#print axioms fullTrace_noSpuriousRegular
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
