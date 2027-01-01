import Deck898ActualGerms
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GC03
variable {E F H M:Type*}
 [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
 [TopologicalSpace H] (I:ModelWithCorners ℝ F H)
 [TopologicalSpace M] [ChartedSpace H M]
theorem deck898_four_packet_germ
 (es:Coord 4≃L[ℝ]E) (P:OpenPartialHomeomorph (Coord 4) (Coord 4))
 (j:OpenPartialHomeomorph (Coord 4) M) (div:Set M)
 (Fs Gs:Coord 4→Coord 4→ℝ) (A:Set (Coord 4)) (u:Coord 4)
 (packet:Four890PhysicalCoordinates j div P Fs Gs A u)
 (maps:MapsTo P A j.source)
 (sj:ContMDiffOn 𝓘(ℝ,Coord 4) I ∞ j j.source)
 (sij:ContMDiffOn I 𝓘(ℝ,Coord 4) ∞ j.symm j.target)
 (D:M→M) (sd:ContMDiff I I ∞ D)
 (x:E) (hx:x∈es '' A) (ht:D (native895Forward es P j x)∈j '' (P '' A)):
 Deck898Germ I (native895Forward es P j) (native895Inverse es P j) D x :=
 deck898_native895_representative I es P j A packet.1 packet.2.2.1 maps
   packet.2.2.2.1 packet.2.2.2.2.1 sj sij D sd x hx ht
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
