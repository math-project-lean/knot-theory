import OriginalR013CanonicalOutgoingTrace
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology UniformSpace
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u v w
variable {R:Type u} {Y:Type v} {Z:Type w} [TopologicalSpace R] [TopologicalSpace Y] [TopologicalSpace Z] [T3Space Z]
theorem denseOpenTraceExtension (q:R→Y) (iq:IsEmbedding q) (f:R→Z) (cf:Continuous f) (O:Set Y)
    (reach:∀ y∈O,∃ u:ℕ→R,(∀j,q (u j)∈O) ∧ Tendsto (fun j=>q (u j)) atTop (𝓝 y))
    (limits:∀y∈O,∃z:Z,Tendsto f (comap q (𝓝 y)) (𝓝 z)) :
    ∃! F:O→Z,Continuous F ∧ ∀r:R,∀h:q r∈O,F ⟨q r,h⟩=f r := by
  let T:=q ⁻¹' O
  let e:T→O:=fun u=>⟨q u.val,u.property⟩
  let f0:T→Z:=fun u=>f u.val
  have ce:Continuous e:=(iq.continuous.comp continuous_subtype_val).subtype_mk _
  have ie:IsInducing e:=IsInducing.of_comp ce continuous_subtype_val (iq.isInducing.comp IsEmbedding.subtypeVal.isInducing)
  have dense:DenseRange e:=by
    intro y
    obtain ⟨u,hu,h⟩:=reach y.val y.property
    let v:ℕ→T:=fun j=>⟨u j,hu j⟩
    have lim:Tendsto (fun j=>e (v j)) atTop (𝓝 y):=tendsto_subtype_rng.mpr h
    exact mem_closure_of_tendsto lim (Eventually.of_forall (fun j=>mem_range_self (v j)))
  let di:IsDenseInducing e:=⟨ie,dense⟩
  have cf0:Continuous f0:=cf.comp continuous_subtype_val
  have hl (y:O):∃z:Z,Tendsto f0 (comap e (𝓝 y)) (𝓝 z):=by
    obtain ⟨z,hz⟩:=limits y.val y.property
    refine ⟨z,hz.comp ?_⟩
    apply tendsto_comap_iff.mpr
    have loc:Tendsto e (comap e (𝓝 y)) (𝓝 y):=tendsto_comap
    exact (continuous_subtype_val.tendsto y).comp loc
  refine ⟨di.extend f0,⟨di.continuous_extend hl,?_⟩,?_⟩
  · intro r hr
    exact di.extend_eq cf0 ⟨r,hr⟩
  · rintro F ⟨cf',eq⟩
    exact (di.extend_unique (fun r:T=>eq r.val r.property) cf').symm
#print axioms denseOpenTraceExtension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
