import Same913JointWindow
import Native900Packet
import Axis903ActualNeighborhoods
import Incoming906OriginalGermsV4
import Posted906PuncturedSmooth
import Regular908SameD4V4
open Set Filter Manifold Topology
open scoped Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#check Registered913DeckFour.ofRegistered
#check incoming903_same_L_axis_neighborhood
#check incoming906_same_L_ordinary_germs
#check incoming908_same_D4_window
#check native900_primitive_packet
example {E M:Type*} [TopologicalSpace E] [TopologicalSpace M]
    (f:E→M) (g:M→E) (S:Set E) (h:LeftInvOn g f S) (x:E) (hx:x∈S):g (f x)=x:= h hx
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
