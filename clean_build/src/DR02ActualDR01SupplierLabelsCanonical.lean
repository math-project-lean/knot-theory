import DR02ActualDR01SupplierBase

universe uRaw36

/- Source only. This supplier does not claim that all GC10 slots qualify. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Finset
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualDR01LocalSupplier
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel GC01 SC01 DR01
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "F" => SC01.Filled x d n
local notation "copy₁" => inclusion (actualBoundary x d n hn) true
local notation "DF" => range copy₁
local notation "P" => (rawSelected x d n hn raw)

local notation "DD" => (originalDR01 x d n hn raw)

set_option maxHeartbeats 1400000 in
theorem canonical_DR01_labels_readback :
    (DD).labels = (actualGC12Selection x d n hn raw (GC12Data.actual x d n hn raw)).labels :=
  (actualDR01Data_cover_readback x d n hn raw
    (actualSC01Data x d n hn) (GC12Data.actual x d n hn raw)).2

#print axioms canonical_DR01_labels_readback

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualDR01LocalSupplier
