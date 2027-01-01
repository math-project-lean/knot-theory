import NeutralJet036

noncomputable section
open Set
open Function
open Filter
open Topology
open MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace Knot036.Trivial
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 11500
universe u v
variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V)
local notation "C" => Geometry.GG37.nativeColour A V B

variable [T2Space M]
theorem strip_tensor (K : LocalConnectionCoefficients A V) (g : NativeMetricData A)
    (h : K.christoffel = P026LC.nativeLC A g)
    {q : ℕ} (i : A.Chart) (T : A.Model → NativeOrdered A.dimension q (V i)) (z : A.Model) :
    orderedCovariantTensor (silent A V g) i T z =
      orderedCovariantTensor K i T z - colourConnectionTensor K i z (T z) := by
  have he : colourConnectionTensor (silent A V g) i z (T z) = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    rw [colourConnectionTensor_apply]
    rfl
  have ht : tangentConnectionTensor (silent A V g) i z (T z) =
      tangentConnectionTensor K i z (T z) := by
    unfold tangentConnectionTensor
    rw [h]
    rfl
  unfold orderedCovariantTensor
  rw [ht,he]
  abel
#print axioms strip_tensor
end Knot036.Trivial
end
