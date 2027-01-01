import SameMeasuredOpenCollar
import FullTraceNoSpuriousRegular
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Function Set Filter Topology UniformSpace MeasureTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u v w t b
theorem commonRegularMeasure_traceMass {X:Type u} {Y:Type v} {W:Type w} {C:Type t}
    [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace C]
    (v:X→W) (c:X→C) (mv:MeasurableEmbedding v) (mc:MeasurableEmbedding c)
    (m:Measure X) (p:Y→W) (T:Y→C) (eq:∀y x,T y=c x ↔ p y=v x) (B:Set Y):
    Measure.map c m (T '' B)=Measure.map v m (p '' B) := by
  rw [mc.map_apply,mv.map_apply]
  congr 1
  ext x
  constructor
  · rintro ⟨y,byy,ey⟩
    exact ⟨y,byy,(eq y x).mp ey⟩
  · rintro ⟨y,byy,ey⟩
    exact ⟨y,byy,(eq y x).mpr ey⟩

theorem traceMeasure_preimages {X:Type u} {Y:Type v} {W:Type w} {C:Type t}
    (v:X→W) (c:X→C) (p:Y→W) (T:Y→C) (eq:∀y x,T y=c x ↔ p y=v x) (B:Set Y):
    c ⁻¹' (T '' B)=v ⁻¹' (p '' B) := by
  ext x
  constructor
  · rintro ⟨y,yB,e⟩; exact ⟨y,yB,(eq y x).mp e⟩
  · rintro ⟨y,yB,e⟩; exact ⟨y,yB,(eq y x).mpr e⟩

theorem chosenPhysicalTraceFibre {X:Type u} {Y:Type v} {R:Type w} {W:Type t}
    [Xtop:TopologicalSpace X] [TopologicalSpace W] [T2Space W]
    (A:EMetricSpace X) (ht:A.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=Xtop)
    (q:R→Y) (r:R→X) (v:X→W) (cv:Continuous v) (p:Y→W) (O:Set Y)
    (nonbot:∀w:W,(comap v (𝓝 w)).NeBot) (fib:∀y z,p y=v z → ∃a:R,q a=y ∧ r a=z):
    letI:=A
    ∀ T:O→Completion X, (∀a:R,∀h:q a∈O,T ⟨q a,h⟩=(r a:Completion X)) →
     (∀y:O,Tendsto (fun z:X=>(z:Completion X)) (comap v (𝓝 (p y.val))) (𝓝 (T y))) →
      ∀y:O,∀z:X,T y=(z:Completion X) ↔ p y.val=v z := by
  letI:=A
  intro T ag tr y z
  constructor
  · intro e
    have lim:=tr y
    rw [e] at lim
    exact (compatible_completion_limit_original_point A ht v cv (p y.val) (nonbot _) z lim).symm
  · intro e
    obtain ⟨a,ay,az⟩:=fib _ _ e
    have h:q a∈O:=ay ▸ y.property
    have aeq:(⟨q a,h⟩:O)=y:=Subtype.ext ay
    rw [←aeq,ag a h,az]
#print axioms commonRegularMeasure_traceMass
#print axioms chosenPhysicalTraceFibre
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
