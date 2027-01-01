import DR02ActualDR01SupplierCenters
import DR02ActualDR01SupplierLocalKernel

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

abbrev LocalOpen (s : Finset (↥((rawSelected x d n hn raw).partition.labels))) :
    TopologicalSpace.Opens F :=
  LocalOpenOfCentersSubset x d n hn raw s (centers_in_DR01_cover x d n hn raw s)

theorem localOpen_eq_W (s : Finset (↥((rawSelected x d n hn raw).partition.labels))) :
    LocalOpen x d n hn raw s = W x d n hn raw s :=
  localOpen_eq_W_of_centers_subset x d n hn raw s (centers_in_DR01_cover x d n hn raw s)

def selectedLocal (s : Finset (↥((rawSelected x d n hn raw).partition.labels))) (hs : s.Nonempty)
    (hboundary : ∀ i ∈ s, (((P).partition.index i).val).val ∉ range (actualInteriorInclusion x d n hn))
    (hW : Nonempty (W x d n hn raw s)) :
    ActualLocalDR01Data x d n hn (LocalOpen x d n hn raw s) :=
  selectedLocalOfCentersSubset x d n hn raw s hs hboundary (centers_in_DR01_cover x d n hn raw s) hW

/-- The original local integral, on the same W and with only native DR01
eligibility. The label-membership argument is discharged unconditionally. -/
def KrelOnW (s : Finset (↥((rawSelected x d n hn raw).partition.labels))) (hs : s.Nonempty)
    (hboundary : ∀ i ∈ s, (((P).partition.index i).val).val ∉ range (actualInteriorInclusion x d n hn))
    (hW : Nonempty (W x d n hn raw s)) (q : ℕ) :
    localRelative x d n hn (W x d n hn raw s) (q+1) →ₗ[ℂ]
      localRelative x d n hn (W x d n hn raw s) q :=
  KrelOnWOfCentersSubset x d n hn raw s hs hboundary
    (centers_in_DR01_cover x d n hn raw s) hW q

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualDR01LocalSupplier
