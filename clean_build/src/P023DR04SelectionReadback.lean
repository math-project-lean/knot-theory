import P023DR04Labels
import P023ActualLocalData

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open Set

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023DR04
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel GC01 SC01 DR01
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
open DR02ActualDR01LocalSupplier
attribute [local irreducible] rawSelected

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "P" => rawSelected x d n hn raw
local notation "DI" => range (actualInteriorInclusion x d n hn)

/-- The P023 fixed parent is exactly the native DR04 supplier's parent. -/
theorem parent_readback :
    P023Actual.parent x d n hn raw = originalDR01 x d n hn raw := rfl

variable (s : Finset (P023DR04Labels.Label x d n hn raw)) (hs : s.Nonempty)
variable (hW : Nonempty (W x d n hn raw s))

/-- The new comparison is called on the native supplier's literal local open. -/
theorem localOpen_readback :
    P023Actual.openAt x d n hn raw (geometricCenters x d n hn raw s)
      (centers_in_DR01_cover x d n hn raw s) = LocalOpen x d n hn raw s := rfl

/-- This is equality of actual opens, not just an isomorphic replacement. -/
theorem W_readback :
    P023Actual.openAt x d n hn raw (geometricCenters x d n hn raw s)
      (centers_in_DR01_cover x d n hn raw s) = W x d n hn raw s :=
  localOpen_eq_W x d n hn raw s

/-- The boundary receiver retains the entire originally selected local
DR01 object, hence its actual b, H, K and Krel. -/
theorem boundaryLocal_readback
    (hb : ∀ i ∈ s, (((P).partition.index i).val).val ∉ DI) :
    P023Actual.boundaryLocal x d n hn raw (geometricCenters x d n hn raw s)
      (centers_nonempty x d n hn raw s hs) (centers_in_DR01_cover x d n hn raw s)
      (qualifying_intersection_of_centers_subset x d n hn raw s
        (centers_in_DR01_cover x d n hn raw s) hW)
      (qualifying_boundary x d n hn raw s hb) = selectedLocal x d n hn raw s hs hb hW := rfl

#print axioms parent_readback
#print axioms localOpen_readback
#print axioms W_readback
#print axioms boundaryLocal_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023DR04
