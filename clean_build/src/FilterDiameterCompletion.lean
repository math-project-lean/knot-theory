import Mathlib.Topology.MetricSpace.Completion
open Filter Topology UniformSpace Set
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u v w
variable {X:Type u} [EMetricSpace X] {Y:Type v} [TopologicalSpace Y] {R:Type w}
theorem onePointUniformCompletionTrace (q:R→Y) (f:R→X) (y:Y)
    (reach:∃ u:ℕ→R,Tendsto (fun n=>q (u n)) atTop (𝓝 y))
    (sm:∀ e:ℝ,0<e → ∃ C:Set Y,IsOpen C ∧ y∈C ∧ ∀ a b:R,q a∈C → q b∈C → edist (f a) (f b)<ENNReal.ofReal e) :
    ∃! z:Completion X,Tendsto (fun a=>(f a:Completion X)) (comap q (𝓝 y)) (𝓝 z) := by
  let l:=comap q (𝓝 y)
  obtain ⟨u,hu⟩:=reach
  have xu:Tendsto u atTop l:=(tendsto_comap_iff.mpr hu)
  have : l.NeBot:=xu.neBot
  have hc:Cauchy (map f l):=by
    apply EMetric.cauchy_iff.mpr
    refine ⟨Filter.NeBot.ne inferInstance,?_⟩
    intro e he
    let e0:ENNReal:=min e 1
    have h0:0<e0:=lt_min he zero_lt_one
    have ht:e0≠⊤:=ne_of_lt ((min_le_right e 1).trans_lt ENNReal.one_lt_top)
    obtain ⟨C,oc,pc,diam⟩:=sm e0.toReal (ENNReal.toReal_pos (ne_of_gt h0) ht)
    have mem:q ⁻¹' C∈l:=preimage_mem_comap (oc.mem_nhds pc)
    refine ⟨f '' (q ⁻¹' C),image_mem_map mem,?_⟩
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    have d:=diam a b ha hb
    rw [ENNReal.ofReal_toReal ht] at d
    exact d.trans_le (min_le_left _ _)
  have hcc:=hc.map (Completion.uniformContinuous_coe X)
  have finalC:Cauchy (map (fun a=>(f a:Completion X)) l):=by
    simpa only [Filter.map_map,Function.comp_def] using hcc
  obtain ⟨z,hz⟩:=CompleteSpace.complete finalC
  refine ⟨z,hz,?_⟩
  intro v hv
  exact tendsto_nhds_unique hv hz
#print axioms onePointUniformCompletionTrace
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
