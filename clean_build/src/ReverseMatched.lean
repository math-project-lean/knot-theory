import FrameTransfer
import AlignedCharts
import NativePairNorm
import K036SourceInverse
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace Knot036.Return
open KnotHolonomy.ContractRevision20261117.SourceForward0306 P043CoreCapCylinderTargetGeometry
open P037NativeAtlas P043RotationPartialCopy P043CoreCapCylinderTargetTransport
universe v w r w' r'
variable {M N ι κ : Type v} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  {E' : Type w'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type r'} [TopologicalSpace H'] [ChartedSpace H' N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)
  (D : κ→PartialDiffeomorph J 𝓘(ℝ,NativeE 4) N (NativeE 4) ∞)
  (newcovers : ∀p : N,∃i,p∈(D i).source)
  (F : PartialDiffeomorph J I N M ∞)
  (gin : NativeMetricData (ofDiffeomorphicCover I C covers))
  (gout : NativeMetricData (ofDiffeomorphicCover J D newcovers))


theorem reverse_matched (pairs : PositivePairs I J C covers D newcovers F gin gout)
    (f : M → ℝ) (hf : tsupport f ⊆ F.target) :
    Matched J I D newcovers C covers F.symm f gout gin := by
  intro p h
  have hp : p ∈ F.target := hf (subset_tsupport _ h)
  obtain ⟨i,j,T,hj,hi,hd,hm,hs⟩ := pairs (F.symm p) (F.map_target hp)
  have he : F (F.symm p) = p := F.right_inv hp
  rw [he] at hi hd hm
  exact ⟨j,i,T,hi,hj,hd,hm,hs⟩

#print axioms reverse_matched
end Knot036.Return
end
