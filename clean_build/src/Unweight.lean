import TransferGraph
import WeightRead
import WeightChart
import WeightBounds

/-! For the compact base, discard the positive weight before doing any
kernel construction. The completed target is the genuine two-slot target. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 10500
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace Knot036.NativeGraph
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P036OriginalTargetDensity P043NativeChannelCores P039OriginalChannelDensity
open P053N12OriginalChannelDifferential NativePositiveWeights
open Filter Topology Set
open scoped Topology ContDiff
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
universe u v
variable (D : OriginalNativeAnalyticChannel.{u,v}) (B : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
local notation "W" => coreEquiv (D.ordered 1).toNativeLinearTransport D.weight
local notation "V" => targetEquiv (D.ordered 0) D.alternating2 D.hodge D.weight
local notation "ordinary" => graphPiece D (plain D B)
local notation "actual" => piece D B

theorem unweight [CompactSpace D.Base]
    (hf : (ordinary).D.IsFredholm)
    (hk : IsCompactOperator (ordinary).J) :
    (actual).D.IsFredholm ∧ IsCompactOperator (actual).J ∧ (actual).D.index = (ordinary).D.index := by
  obtain ⟨c,hc,hu,hl⟩ := compact_weight D
  have h := weight_bounds D c hc hu hl
  exact Excision.transfer_index (actual) (ordinary) W V c hc h.1 h.2 (weight_read D B) hf hk

#print axioms unweight
end Knot036.NativeGraph
end
