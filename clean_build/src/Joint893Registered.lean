import Registered890FourLawV2
import Incoming880CanonicalWindowV2
import Outgoing884D3Consumer
import Outgoing882OriginalMatrixV2
import Incoming882OriginalMatrixV2
import Incoming878HonestDomain
import GC887Nonnegative
noncomputable section
set_option autoImplicit false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03
#check registered890_actual_four_metric
#check incoming880_canonical_window_pair
#check outgoing884_D3_registered_pairs
example {A M:Type*} [TopologicalSpace A] [TopologicalSpace M] (q₀:A) (s:A→Coord 4)
  (hs:IsOpenEmbedding s) (t:A→M) (ht:IsOpenEmbedding t)
  (j:OpenPartialHomeomorph (Coord 4) M) (v:Coord 4)
  (hv:v∈(coordinate880Partial q₀ s hs t ht j).target):j v∈range t:=
  ((coordinate880_target_iff q₀ s hs t ht j v).1 hv).2
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
