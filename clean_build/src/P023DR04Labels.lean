import DR02ActualDR01LocalSupplier
import DR02RelativeWeightRestriction

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023DR04Labels
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel GC01 SC01 DR01
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
open DR02ActualDR01LocalSupplier

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "DF" => range (inclusion (actualBoundary x d n hn) true)
local notation "DI" => range (actualInteriorInclusion x d n hn)

/-- The receiver retains the original GC10 horizontal labels themselves. -/
abbrev Label := ↥((rawSelected x d n hn raw).partition.labels)

/-- Literal original DR01 parent used by the unchanged DR04 local supplier. -/
theorem original_DR01_readback :
    originalDR01 x d n hn raw =
      actualDR01Data x d n hn raw (actualSC01Data x d n hn)
        (GC12Data.actual x d n hn raw) := rfl

/-- Passing to the original geometric centers preserves inclusions. -/
theorem centers_mono {s t : Finset (Label x d n hn raw)} (hst : s ⊆ t) :
    geometricCenters x d n hn raw s ⊆ geometricCenters x d n hn raw t := by
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨i,hst hi,rfl⟩

/-- The native supplier identifies the complete actual opens, including
their original boundary faces, without changing the horizontal labels. -/
theorem open_readback (s : Finset (Label x d n hn raw)) :
    actualIntersectionOpen x d n hn (originalDR01 x d n hn raw).S
      (originalDR01 x d n hn raw).labels (originalDR01 x d n hn raw).open_sets
      (geometricCenters x d n hn raw s) (centers_in_DR01_cover x d n hn raw s) =
        W x d n hn raw s :=
  localOpen_eq_W x d n hn raw s

/-- The actual restriction is contravariant in the original finite labels. -/
theorem localOpen_antitone {s t : Finset (Label x d n hn raw)} (hst : s ⊆ t) :
    LocalOpen x d n hn raw t ≤ LocalOpen x d n hn raw s := by
  rw [localOpen_eq_W x d n hn raw t, localOpen_eq_W x d n hn raw s]
  exact DR02RelativeWeightRestriction.actual_W_anti x d n hn raw hst

/-- Interior eligibility uses an actual member of the unchanged partition,
not an additional boundary assumption on every nonempty slot. -/
theorem interior_center (s : Finset (Label x d n hn raw))
    (i : Label x d n hn raw) (hi : i ∈ s)
    (hinterior : (((rawSelected x d n hn raw).partition.index i).val).val ∈ DI) :
    ∃ p : DF, p ∈ geometricCenters x d n hn raw s ∧ p.val ∈ DI :=
  ⟨((rawSelected x d n hn raw).partition.index i).val, ⟨i,hi,rfl⟩, hinterior⟩

#print axioms original_DR01_readback
#print axioms centers_mono
#print axioms open_readback
#print axioms localOpen_antitone
#print axioms interior_center
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023DR04Labels
