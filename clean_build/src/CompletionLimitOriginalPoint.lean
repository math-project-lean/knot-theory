import OriginalIncomingGlobalTraceInjectivity
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology UniformSpace
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
universe u v
theorem completion_limit_original_point {X:Type u} {W:Type v} [EMetricSpace X] [TopologicalSpace W] [T2Space W]
    (val:X→W) (cv:Continuous val) (L:Filter X) [L.NeBot] (w:W)
    (src:Tendsto val L (𝓝 w)) (r:X) (tr:Tendsto (fun x:X=>(x:Completion X)) L (𝓝 (r:Completion X))) :
    val r=w := by
  have ind:= (Completion.isUniformEmbedding_coe (α:=X)).isEmbedding.isInducing
  have lr:Tendsto id L (𝓝 r) := ind.tendsto_nhds_iff.mpr tr
  exact tendsto_nhds_unique (cv.continuousAt.tendsto.comp lr) src

theorem compatible_completion_limit_original_point {X:Type u} {W:Type v} [T:TopologicalSpace X]
    [TopologicalSpace W] [T2Space W] (A:EMetricSpace X)
    (top:A.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=T) (val:X→W) (cv:Continuous val)
    (w:W) (hn:(comap val (𝓝 w)).NeBot) (r:X):
    letI:=A
    Tendsto (fun x:X=>(x:Completion X)) (comap val (𝓝 w)) (𝓝 (r:Completion X)) → val r=w := by
  intro tr
  exact @completion_limit_original_point X W A _ _ val (top.symm ▸ cv) _ hn w tendsto_comap r tr
#print axioms compatible_completion_limit_original_point
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
