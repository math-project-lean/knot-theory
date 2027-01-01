import GeometryCutoffDeckPacket
import GeometryNativeProductTransport
import NativePacketSelfDual

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 250000
open Set Function
open scoped ContDiff Topology
open KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace P038.SelfDualCutoffPacket
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M)
  (V : A.Chart → Type v) [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V)
  (R0 : NativeOrderedTensorData A V B 0)
  (Ra : NativeAlternatingTensorData A V B 2)
  (H : NativeHodgeTwoData A V) (HL : NativeHodgeTwoLaws A V B Ra H)
  {i : A.Chart} {K : Set A.Model} {t : ℕ}
  (c : P038.Cutoffs.NativeCutoff A i K)
local notation "F0" => (fun j => NativeOrdered A.dimension 0 (V j))
local notation "F2" => (fun j => NativeAlternating A.dimension 2 (V j))
local notation "F" => (fun j => F0 j × F2 j)
local notation "R" => P038.NativeProductTransport.transport A F0 F2 R0.toNativeLinearTransport Ra.toNativeLinearTransport
include HL in
theorem field_selfDual
    (G : A.Model → NativeE t →L[ℝ]
      (NativeOrdered A.dimension 0 (V i) × NativeAlternating A.dimension 2 (V i)))
    (hG : ∀ z, z ∈ A.domain i → ∀ w, H.star i z (G z w).2 = (G z w).2)
    (f : A.Model → NativeE t) (z : A.Model) (hz : z ∈ A.domain i) :
    H.star i z (P038CutoffDeckPacket.field A F R c G f z).2 =
      (P038CutoffDeckPacket.field A F R c G f z).2 := by
  let v : A.Model → F i := fun y => c.value y • G y (f y)
  have hp := P038.NativeProductTransport.average_snd A F0 F2
    R0.toNativeLinearTransport Ra.toNativeLinearTransport i v z
  have hd := P038NativePacket.average_selfDual A V B Ra H HL i (fun y => (v y).2)
    (fun y hy => by
      change H.star i y (c.value y • (G y (f y)).2) = c.value y • (G y (f y)).2
      exact ((H.star i y).map_smul _ _).trans
        (congrArg (fun w => c.value y • w) (hG y hy (f y)))) z hz
  exact (congrArg (H.star i z) hp).trans (hd.trans hp.symm)

end P038.SelfDualCutoffPacket
