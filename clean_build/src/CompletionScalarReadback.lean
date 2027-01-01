import ActualPhysicalScalarLipschitz
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Filter Topology UniformSpace Set Function
open scoped Topology ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {X:Type*} [EMetricSpace X]
theorem completionScalar_readback (F:X→ℝ) (uf:UniformContinuous F) (L:Filter X) [L.NeBot]
    (p:Completion X) (trace:Tendsto (fun q:X=>(q:Completion X)) L (𝓝 p))
    (w:ℝ) (lim:Tendsto F L (𝓝 w)) : Completion.extension F p=w := by
  apply tendsto_nhds_unique _ lim
  have ext:Continuous (Completion.extension F):=Completion.continuous_extension
  simpa only [Function.comp_def,Completion.extension_coe uf] using ext.continuousAt.tendsto.comp trace

theorem completionScalar_separates (F:X→ℝ) (uf:UniformContinuous F) (L L':Filter X) [L.NeBot] [L'.NeBot]
    (p q:Completion X) (tp:Tendsto (fun a:X=>(a:Completion X)) L (𝓝 p))
    (tq:Tendsto (fun a:X=>(a:Completion X)) L' (𝓝 q)) (u v:ℝ)
    (tu:Tendsto F L (𝓝 u)) (tv:Tendsto F L' (𝓝 v)) (diff:u≠v): p≠q := by
  intro h
  exact diff ((completionScalar_readback F uf L p tp u tu).symm.trans
    ((congrArg (Completion.extension F) h).trans (completionScalar_readback F uf L' q tq v tv)))
#print axioms completionScalar_readback
#print axioms completionScalar_separates
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
