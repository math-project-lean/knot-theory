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
/-- Exact prefix readback. Both descriptions destruct the same GC12.sameWitness
with the same predicates before the DR01 projection drops the partition. -/
theorem same_S : (DD).S = (P).S := by
  let readGC : GC12Data x d n hn raw := GC12Data.actual x d n hn raw
  let picked : DF → Set (ActualAuxiliaryDouble x d n hn) :=
    (actualGC12Selection x d n hn raw readGC).S
  have fromDR01 : (DD).S = picked :=
    (actualDR01Data_cover_readback x d n hn raw (actualSC01Data x d n hn) readGC).1
  have fromPartition : picked = (P).S := by rfl
  exact fromDR01.trans fromPartition

#print axioms same_S

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualDR01LocalSupplier
