import KnotHolonomy.Geometry.IntrinsicImmersedDisk
import KnotHolonomy.Geometry.ClaspUpperBound
import KnotHolonomy.FrozenTasks20261013.AllProperDomain

/-!
# Original all-proper immersed-disk invariants (tasks 07.02 and 07.03)

The infima below range over every representative in the actual knot class and
EVERY existing intrinsic proper disk. No neatness, collar, positivity of P, or
bound on negative double points is imposed. Counts retain the existing ordered
source/ambient orientations. Intrinsic double-image finiteness is already proved.

`AllProperDomainGoal` is only a statement alias, not a proof of normalization.
All other proofs below are elementary inclusion/infimum consumers of existing
geometry. In particular no total-count equality with collared minima is claimed.
-/
noncomputable section
open scoped ENat
set_option autoImplicit false
namespace KnotHolonomy.ProofContracts20261013.GeometryOriginalInvariants
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.IntrinsicImmersedDisk
open KnotHolonomy.Geometry.NeighborhoodImmersedDisk
open KnotHolonomy.Geometry.ClaspNumber
open KnotHolonomy.Geometry.ClaspUpperBound

/-- Exact reuse of the typechecked request-022 proposition, still unproved. -/
abbrev AllProperDomainGoal : Prop :=
  KnotHolonomy.FrozenTasks20261013.AllProperDomain.Goal

/-- All actual representatives and all original proper disks in their knot class. -/
structure ProperDiskWitness (k : Knot) where
  representative : Representative
  knot_eq : mk representative = k
  disk : IntrinsicProperImmersedDisk representative

/-- Literal restriction of an existing collared map to the native closed disk. -/
def collaredDiskToProper {K : Representative} (D : ImmersedDisk K) :
    IntrinsicProperImmersedDisk K :=
  IntrinsicProperImmersedDisk.ofNeighborhood
    (NeighborhoodProperImmersedDisk.ofCollared D)

@[simp] theorem collaredDiskToProper_total {K : Representative} (D : ImmersedDisk K) :
    intrinsicTotalDoublePointCount (collaredDiskToProper D) = totalDoublePointCount D := by
  exact congrArg Set.ncard
    (IntrinsicProperImmersedDisk.ofNeighborhood_images
      (NeighborhoodProperImmersedDisk.ofCollared D)).1

@[simp] theorem collaredDiskToProper_positive {K : Representative} (D : ImmersedDisk K) :
    intrinsicPositiveDoublePointCount (collaredDiskToProper D) = positiveDoublePointCount D := by
  exact congrArg Set.ncard
    (IntrinsicProperImmersedDisk.ofNeighborhood_images
      (NeighborhoodProperImmersedDisk.ofCollared D)).2

def ProperDiskWitness.ofCollared {k : Knot} (d : DiskWitness k) : ProperDiskWitness k :=
  ⟨d.representative, d.knot_eq, collaredDiskToProper d.disk⟩

/-- Infinity is reserved for an empty witness class; actual nonemptiness is proved below. -/
def properLeastCount {k : Knot} (count : ProperDiskWitness k → ℕ) : ℕ∞ :=
  ⨅ d : ProperDiskWitness k, (count d : ℕ∞)

theorem properLeastCount_le {k : Knot} (count : ProperDiskWitness k → ℕ)
    (d : ProperDiskWitness k) : properLeastCount count ≤ (count d : ℕ∞) := iInf_le _ d

theorem le_properLeastCount_iff {k : Knot} (count : ProperDiskWitness k → ℕ) (n : ℕ∞) :
    n ≤ properLeastCount count ↔ ∀ d, n ≤ (count d : ℕ∞) := le_iInf_iff

theorem properLeastCount_ne_top_iff {k : Knot} (count : ProperDiskWitness k → ℕ) :
    properLeastCount count ≠ ⊤ ↔ Nonempty (ProperDiskWitness k) := ENat.iInf_natCast_ne_top

/-- The original positive clasp cost, without a neatness or collar restriction. -/
def properPositiveClaspCost (k : Knot) : ℕ∞ :=
  properLeastCount (fun d : ProperDiskWitness k => intrinsicPositiveDoublePointCount d.disk)

/-- The original total clasp cost on exactly the same proper-disk domain. -/
def properClaspCost (k : Knot) : ℕ∞ :=
  properLeastCount (fun d : ProperDiskWitness k => intrinsicTotalDoublePointCount d.disk)

theorem properPositiveClaspCost_le_properClaspCost (k : Knot) :
    properPositiveClaspCost k ≤ properClaspCost k := by
  apply le_iInf
  intro d
  exact (properLeastCount_le _ d).trans
    (ENat.natCast_le_natCast.mpr (intrinsicPositiveDoublePointCount_le_total d.disk))

theorem properPositiveClaspCost_le_collared (k : Knot) :
    properPositiveClaspCost k ≤ collaredPositiveClaspCost k := by
  unfold collaredPositiveClaspCost leastCount
  apply le_iInf
  intro d
  exact (properLeastCount_le _ (ProperDiskWitness.ofCollared d)).trans_eq
    (congrArg (fun n : ℕ => (n : ℕ∞)) (collaredDiskToProper_positive d.disk))

theorem properClaspCost_le_collared (k : Knot) :
    properClaspCost k ≤ collaredClaspCost k := by
  unfold collaredClaspCost leastCount
  apply le_iInf
  intro d
  exact (properLeastCount_le _ (ProperDiskWitness.ofCollared d)).trans_eq
    (congrArg (fun n : ℕ => (n : ℕ∞)) (collaredDiskToProper_total d.disk))

theorem nonempty_properDiskWitness (k : Knot) : Nonempty (ProperDiskWitness k) := by
  obtain ⟨d⟩ := nonempty_diskWitness k
  exact ⟨ProperDiskWitness.ofCollared d⟩

theorem properPositiveClaspCost_ne_top (k : Knot) : properPositiveClaspCost k ≠ ⊤ :=
  (properLeastCount_ne_top_iff _).mpr (nonempty_properDiskWitness k)

theorem properClaspCost_ne_top (k : Knot) : properClaspCost k ≠ ⊤ :=
  (properLeastCount_ne_top_iff _).mpr (nonempty_properDiskWitness k)

/-- Nat extraction is made only after unconditional finiteness has been proved. -/
def properPositiveClaspNumber (k : Knot) : ℕ := (properPositiveClaspCost k).toNat

def properClaspNumber (k : Knot) : ℕ := (properClaspCost k).toNat

@[simp] theorem properPositiveClaspNumber_cast (k : Knot) :
    (properPositiveClaspNumber k : ℕ∞) = properPositiveClaspCost k :=
  ENat.natCast_toNat (properPositiveClaspCost_ne_top k)

@[simp] theorem properClaspNumber_cast (k : Knot) :
    (properClaspNumber k : ℕ∞) = properClaspCost k :=
  ENat.natCast_toNat (properClaspCost_ne_top k)

theorem exists_properLeastCount_minimizer {k : Knot} (count : ProperDiskWitness k → ℕ) :
    ∃ d : ProperDiskWitness k, (count d : ℕ∞) = properLeastCount count := by
  let := nonempty_properDiskWitness k
  exact ENat.exists_eq_iInf (fun d : ProperDiskWitness k => (count d : ℕ∞))

theorem exists_positive_proper_minimizer (k : Knot) :
    ∃ d : ProperDiskWitness k,
      intrinsicPositiveDoublePointCount d.disk = properPositiveClaspNumber k := by
  obtain ⟨d, hd⟩ := exists_properLeastCount_minimizer
    (fun d : ProperDiskWitness k => intrinsicPositiveDoublePointCount d.disk)
  exact ⟨d, ENat.natCast_inj.mp (hd.trans (properPositiveClaspNumber_cast k).symm)⟩

theorem exists_total_proper_minimizer (k : Knot) :
    ∃ d : ProperDiskWitness k,
      intrinsicTotalDoublePointCount d.disk = properClaspNumber k := by
  obtain ⟨d, hd⟩ := exists_properLeastCount_minimizer
    (fun d : ProperDiskWitness k => intrinsicTotalDoublePointCount d.disk)
  exact ⟨d, ENat.natCast_inj.mp (hd.trans (properClaspNumber_cast k).symm)⟩

theorem le_properPositiveClaspCost_iff (k : Knot) (n : ℕ∞) :
    n ≤ properPositiveClaspCost k ↔
      ∀ (K : Representative), mk K = k → ∀ D : IntrinsicProperImmersedDisk K,
        n ≤ (intrinsicPositiveDoublePointCount D : ℕ∞) := by
  rw [properPositiveClaspCost, le_properLeastCount_iff]
  constructor
  · intro h K hK D
    exact h ⟨K, hK, D⟩
  · intro h d
    exact h d.representative d.knot_eq d.disk

theorem le_properClaspCost_iff (k : Knot) (n : ℕ∞) :
    n ≤ properClaspCost k ↔
      ∀ (K : Representative), mk K = k → ∀ D : IntrinsicProperImmersedDisk K,
        n ≤ (intrinsicTotalDoublePointCount D : ℕ∞) := by
  rw [properClaspCost, le_properLeastCount_iff]
  constructor
  · intro h K hK D
    exact h ⟨K, hK, D⟩
  · intro h d
    exact h d.representative d.knot_eq d.disk

/-- Exact receiver for the universal original-disk lower supplier (including P=0). -/
theorem le_properPositiveClaspNumber_iff (k : Knot) (n : ℕ) :
    n ≤ properPositiveClaspNumber k ↔
      ∀ (K : Representative), mk K = k → ∀ D : IntrinsicProperImmersedDisk K,
        n ≤ intrinsicPositiveDoublePointCount D := by
  constructor
  · intro h K hK D
    apply ENat.natCast_le_natCast.mp
    exact ((le_properPositiveClaspCost_iff k (n : ℕ∞)).mp
      (by simpa only [properPositiveClaspNumber_cast] using ENat.natCast_le_natCast.mpr h)) K hK D
  · intro h
    apply ENat.natCast_le_natCast.mp
    rw [properPositiveClaspNumber_cast]
    exact (le_properPositiveClaspCost_iff k (n : ℕ∞)).mpr
      (fun K hK D => ENat.natCast_le_natCast.mpr (h K hK D))

theorem le_properClaspNumber_iff (k : Knot) (n : ℕ) :
    n ≤ properClaspNumber k ↔
      ∀ (K : Representative), mk K = k → ∀ D : IntrinsicProperImmersedDisk K,
        n ≤ intrinsicTotalDoublePointCount D := by
  constructor
  · intro h K hK D
    apply ENat.natCast_le_natCast.mp
    exact ((le_properClaspCost_iff k (n : ℕ∞)).mp
      (by simpa only [properClaspNumber_cast] using ENat.natCast_le_natCast.mpr h)) K hK D
  · intro h
    apply ENat.natCast_le_natCast.mp
    rw [properClaspNumber_cast]
    exact (le_properClaspCost_iff k (n : ℕ∞)).mpr
      (fun K hK D => ENat.natCast_le_natCast.mpr (h K hK D))

/-- The actual Nat value is a lower bound on every witness, not only an attained value. -/
theorem properPositiveClaspNumber_le_count {k : Knot} (d : ProperDiskWitness k) :
    properPositiveClaspNumber k ≤ intrinsicPositiveDoublePointCount d.disk :=
  (le_properPositiveClaspNumber_iff k _).mp le_rfl d.representative d.knot_eq d.disk

theorem properClaspNumber_le_count {k : Knot} (d : ProperDiskWitness k) :
    properClaspNumber k ≤ intrinsicTotalDoublePointCount d.disk :=
  (le_properClaspNumber_iff k _).mp le_rfl d.representative d.knot_eq d.disk

theorem properPositiveClaspNumber_le_properClaspNumber (k : Knot) :
    properPositiveClaspNumber k ≤ properClaspNumber k := by
  apply ENat.natCast_le_natCast.mp
  rw [properPositiveClaspNumber_cast, properClaspNumber_cast]
  exact properPositiveClaspCost_le_properClaspCost k

theorem properClaspNumber_le_geometricUnknottingNumber (k : Knot) :
    properClaspNumber k ≤ geometricUnknottingNumber k := by
  apply ENat.natCast_le_natCast.mp
  rw [properClaspNumber_cast]
  exact (properClaspCost_le_collared k).trans
    (collaredClaspCost_le_geometricUnknottingNumber k)

/-- Concrete outputs of task 07.03; this is proved below, not an assumed certificate. -/
def OriginalInvariantGoal : Prop :=
  ∀ k : Knot,
    Nonempty (ProperDiskWitness k) ∧
    properPositiveClaspCost k ≠ ⊤ ∧ properClaspCost k ≠ ⊤ ∧
    (properPositiveClaspNumber k : ℕ∞) = properPositiveClaspCost k ∧
    (properClaspNumber k : ℕ∞) = properClaspCost k ∧
    properPositiveClaspNumber k ≤ properClaspNumber k ∧
    properClaspNumber k ≤ geometricUnknottingNumber k ∧
    (∃ d : ProperDiskWitness k, intrinsicPositiveDoublePointCount d.disk = properPositiveClaspNumber k) ∧
    (∃ d : ProperDiskWitness k, intrinsicTotalDoublePointCount d.disk = properClaspNumber k)

theorem originalInvariants : OriginalInvariantGoal := fun k =>
  ⟨nonempty_properDiskWitness k, properPositiveClaspCost_ne_top k, properClaspCost_ne_top k,
    properPositiveClaspNumber_cast k, properClaspNumber_cast k,
    properPositiveClaspNumber_le_properClaspNumber k,
    properClaspNumber_le_geometricUnknottingNumber k,
    exists_positive_proper_minimizer k, exists_total_proper_minimizer k⟩

end KnotHolonomy.ProofContracts20261013.GeometryOriginalInvariants
