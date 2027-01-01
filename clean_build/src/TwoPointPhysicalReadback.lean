import LiteralTraceMassComparison
open Filter Set Topology UniformSpace Function
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u v w
def FullCompletedDistanceReadback {X:Type u} (A:EMetricSpace X):
    letI:=A; Completion X→Completion X→ENNReal→Prop:=
  letI:=A
  fun p q l=>Tendsto (fun ab:X×X=>A.edist ab.1 ab.2)
    (comap (fun ab:X×X=>((ab.1:Completion X),(ab.2:Completion X))) (𝓝 (p,q))) (𝓝 l)

theorem localOpenChartTwoPointReadback {Y:Type u} {Z:Type v} {X:Type w} [TopologicalSpace Y] [TopologicalSpace Z]
    (e:Y→Z) (oe:IsOpenEmbedding e) (i:X→Z) (d:X→X→ENNReal) (m:Y→Y→ENNReal)
    (cm:Continuous (fun yz:Y×Y=>m yz.1 yz.2)) (B:Set Y) (ob:IsOpen B)
    (eq:∀y∈B,∀z∈B,∀a b:X,e y=i a → e z=i b → d a b=m y z)
    (y z:Y) (hy:y∈B) (hz:z∈B):
    Tendsto (fun ab:X×X=>d ab.1 ab.2) (comap (fun ab:X×X=>(i ab.1,i ab.2)) (𝓝 (e y,e z))) (𝓝 (m y z)):=by
  intro U hU
  have pU:(fun yz:Y×Y=>m yz.1 yz.2) ⁻¹' U ∈ 𝓝 (y,z):=cm.continuousAt hU
  obtain ⟨C,sub,oc,mem⟩:=mem_nhds_iff.mp pU
  let D:=C ∩ B ×ˢ B
  have od:IsOpen D:=oc.inter (ob.prod ob)
  have mD:(y,z)∈D:=⟨mem,hy,hz⟩
  let E:=Prod.map e e
  have oE:IsOpenMap E:=oe.isOpenMap.prodMap oe.isOpenMap
  have nh:E '' D∈𝓝 (e y,e z):=(oE _ od).mem_nhds ⟨(y,z),mD,rfl⟩
  apply Filter.mem_comap.mpr
  refine ⟨E '' D,nh,?_⟩
  rintro ⟨a,b⟩ ⟨⟨s,t⟩,hst,post⟩
  change d a b∈U
  rw [eq s hst.2.1 t hst.2.2 a b (congrArg Prod.fst post) (congrArg Prod.snd post)]
  exact sub hst.1
#print axioms localOpenChartTwoPointReadback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
