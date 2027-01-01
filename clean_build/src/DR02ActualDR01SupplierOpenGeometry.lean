import DR02ActualDR01SupplierPrefixS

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

/-- Only this readback set uses the existing map to geometric centers.
The original horizontal Finset of GC10 labels is unchanged. -/
def geometricCenters (s : Finset (↥((rawSelected x d n hn raw).partition.labels))) : Set DF :=
  (fun i : (↥((rawSelected x d n hn raw).partition.labels)) => ((P).partition.index i).val) '' (↑s : Set (↥((rawSelected x d n hn raw).partition.labels)))

theorem centers_nonempty (s : Finset (↥((rawSelected x d n hn raw).partition.labels))) (hs : s.Nonempty) :
    (geometricCenters x d n hn raw s).Nonempty := by
  obtain ⟨i,hi⟩ := hs
  exact ⟨((P).partition.index i).val, i, hi, rfl⟩

/-- This unconditional inclusion uses precisely the original GC10 index map;
it does not claim membership in the separately read-out DR01 label Finset. -/
theorem centers_in_partition (s : Finset (↥((rawSelected x d n hn raw).partition.labels))) :
    geometricCenters x d n hn raw s ⊆ (↑(P).a : Set DF) := by
  rintro _ ⟨i, _, rfl⟩
  exact ((P).partition.index i).property

/-- The original DR01 API requires this exact inclusion. Its discharge for
the partition above is a separate obligation, not supplied here. -/
abbrev LocalOpenOfCentersSubset
    (s : Finset (↥((rawSelected x d n hn raw).partition.labels)))
    (hcenters : geometricCenters x d n hn raw s ⊆ (↑(DD).labels : Set DF)) :
    TopologicalSpace.Opens F :=
  actualIntersectionOpen x d n hn (DD).S (DD).labels (DD).open_sets
    (geometricCenters x d n hn raw s) hcenters

private theorem mem_W (s : Finset (↥((rawSelected x d n hn raw).partition.labels))) (z : F) :
    z ∈ W x d n hn raw s ↔ ∀ i ∈ s, copy₁ z ∈ (P).S ((P).partition.index i).val := by
  constructor
  · intro hz i hi
    exact mem_iInter₂.mp hz i hi
  · intro h
    exact mem_iInter₂.mpr h

/-- Literal equality of opens, including points and the induced SC01 face. -/
theorem localOpen_eq_W_of_centers_subset
    (s : Finset (↥((rawSelected x d n hn raw).partition.labels)))
    (hcenters : geometricCenters x d n hn raw s ⊆ (↑(DD).labels : Set DF)) :
    LocalOpenOfCentersSubset x d n hn raw s hcenters = W x d n hn raw s := by
  ext z
  have leftMem := actualIntersectionOpen_mem x d n hn (DD).S (DD).labels (DD).open_sets
    (geometricCenters x d n hn raw s) hcenters z
  refine leftMem.trans (Iff.trans ?_ (mem_W x d n hn raw s z).symm)
  rw [same_S x d n hn raw]
  constructor
  · intro hz i hi
    exact mem_iInter₂.mp hz.1 _ ⟨i,hi,rfl⟩
  · intro hz
    refine ⟨?_, ⟨z,rfl⟩⟩
    apply mem_iInter₂.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact hz i hi

theorem qualifying_boundary (s : Finset (↥((rawSelected x d n hn raw).partition.labels)))
    (hboundary : ∀ i ∈ s, (((P).partition.index i).val).val ∉ range (actualInteriorInclusion x d n hn)) :
    ∀ p ∈ geometricCenters x d n hn raw s, p.val ∉ range (actualInteriorInclusion x d n hn) := by
  rintro _ ⟨i,hi,rfl⟩
  exact hboundary i hi

theorem qualifying_intersection_of_centers_subset
    (s : Finset (↥((rawSelected x d n hn raw).partition.labels)))
    (hcenters : geometricCenters x d n hn raw s ⊆ (↑(DD).labels : Set DF))
    (hW : Nonempty (W x d n hn raw s)) :
    ((⋂ p ∈ geometricCenters x d n hn raw s, (DD).S p) ∩ DF).Nonempty := by
  obtain ⟨z⟩ := hW
  have hz : z.val ∈ LocalOpenOfCentersSubset x d n hn raw s hcenters :=
    (localOpen_eq_W_of_centers_subset x d n hn raw s hcenters).symm ▸ z.property
  exact ⟨copy₁ z.val, (actualIntersectionOpen_mem x d n hn (DD).S (DD).labels (DD).open_sets
    (geometricCenters x d n hn raw s) hcenters z.val).mp hz⟩

#print axioms geometricCenters
#print axioms centers_in_partition
#print axioms localOpen_eq_W_of_centers_subset
#print axioms qualifying_boundary
#print axioms qualifying_intersection_of_centers_subset

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualDR01LocalSupplier
