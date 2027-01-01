import FilterDiameterCompletion
open Filter Set Topology UniformSpace
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
theorem fullTrace_pairwiseSmall {X Y:Type*} [EMetricSpace X] [TopologicalSpace Y] (v:X→Y)
    (y:Y) (p:Completion X) (t:Tendsto (fun a:X=>(a:Completion X)) (comap v (𝓝 y)) (𝓝 p))
    (nonbot:(comap v (𝓝 y)).NeBot) (eps:ℝ) (hp:0<eps):
    ∃ V:Set Y,IsOpen V ∧ y∈V ∧ ∀ a b:X,v a∈V → v b∈V → edist a b<ENNReal.ofReal eps:=by
  let : (comap v (𝓝 y)).NeBot:=nonbot
  have hc:Cauchy (comap v (𝓝 y)):=(Completion.isUniformInducing_coe X).cauchy_map_iff.mp t.cauchy_map
  obtain ⟨D,d,diam⟩:=(EMetric.cauchy_iff.mp hc).2 (ENNReal.ofReal eps) (ENNReal.ofReal_pos.mpr hp)
  obtain ⟨U,uU,contain⟩:=Filter.mem_comap.mp d
  obtain ⟨V,sub,oV,yV⟩:=mem_nhds_iff.mp uU
  exact ⟨V,oV,yV,fun a b ha hb=>diam a (contain (sub ha)) b (contain (sub hb))⟩
#print axioms fullTrace_pairwiseSmall
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
