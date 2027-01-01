import DR02ActualDR01SupplierOpenGeometry
import DR02ActualDR01SupplierPrefixLabels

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

/-- The unchanged GC10 partition indices lie in the literal original DR01
label Finset; no additional membership assumption on the caller. -/
theorem centers_in_DR01_cover (s : Finset (↥((rawSelected x d n hn raw).partition.labels))) :
    geometricCenters x d n hn raw s ⊆ (↑(DD).labels : Set DF) :=
  Eq.mpr (congrArg
    (fun labels : Finset DF => geometricCenters x d n hn raw s ⊆ (↑labels : Set DF))
    (same_a x d n hn raw)) (centers_in_partition x d n hn raw s)

#print axioms centers_in_DR01_cover

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualDR01LocalSupplier
