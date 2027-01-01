import Coordinate880Domains
import Anchor871ChartConsumer
import Tri883ChartIsometry
noncomputable section
set_option autoImplicit false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03 GG01 GG25Canonical
#check registered871_chart_global_regular
#check GC05.map883_GC_isometry_smooth_on
example {A M:Type*} [TopologicalSpace A] [TopologicalSpace M] (q₀:A) (s:A→Coord 4)
  (hs:IsOpenEmbedding s) (t:A→M) (ht:IsOpenEmbedding t)
  (j:OpenPartialHomeomorph (Coord 4) M) (v:Coord 4)
  (hv:v∈(coordinate880Partial q₀ s hs t ht j).target):j v∈range t:=
  ((coordinate880_target_iff q₀ s hs t ht j v).1 hv).2
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
