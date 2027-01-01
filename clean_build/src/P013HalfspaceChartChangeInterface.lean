import P013AmbientCoordinates
import P013BoundaryChartChange

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P013SmoothPrism

/-- Exact original halfspace chart transitions supply the open-neighbourhood
interface required by the same ambient-prism composition. -/
theorem halfspaceChartChangeExtensions
    {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 4) Y]
    [IsManifold (𝓡∂ 4) ∞ Y] : ChartChangeExtensions (Y:=Y) (𝓡∂ 4) := by
  intro p q a hp hq
  obtain ⟨V,T,hV,hv,hT,hr⟩ := GC01.halfspace_chartChange_ambient_extension p q a hp hq
  exact ⟨V,T,hV,hv,fun z _ => hT.contDiffAt.contMDiffAt,hr⟩

#print axioms halfspaceChartChangeExtensions
#print axioms chartPrismExtension_of_ambient
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P013SmoothPrism
