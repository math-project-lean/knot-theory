import KnotHolonomy.Dots.SharedGeometry
import KnotHolonomy.Family.StandardUnknotDisk
import Mathlib.Data.ENat.Lattice

/-!
# Extended clasp costs of actual collared immersed disks

We minimize counts of the actual maps in the frozen SharedGeometry disk model,
over ALL representatives of an existing knot type. Empty classes have cost top.
No disk existence, standard-model equivalence or crossing-to-disk construction
is assumed. Those remain separate geometric theorems, so these definitions are
explicitly named collared costs rather than an asserted classical identification.
-/
noncomputable section
namespace KnotHolonomy.Geometry.ClaspNumber
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry

/-- An actual disk, with its actual representative and equality to the chosen knot. -/
structure DiskWitness (k : Knot) where
  representative : Representative
  knot_eq : mk representative = k
  disk : ImmersedDisk representative

/-- Extended least count over the actual witness type; infinity if it is empty. -/
def leastCount {k : Knot} (count : DiskWitness k → ℕ) : ℕ∞ :=
  ⨅ d : DiskWitness k, (count d : ℕ∞)

theorem leastCount_le {k : Knot} (count : DiskWitness k → ℕ) (d : DiskWitness k) :
    leastCount count ≤ (count d : ℕ∞) := iInf_le _ d

theorem le_leastCount_iff {k : Knot} (count : DiskWitness k → ℕ) (n : ℕ∞) :
    n ≤ leastCount count ↔ ∀ d, n ≤ (count d : ℕ∞) := le_iInf_iff

theorem leastCount_ne_top_iff {k : Knot} (count : DiskWitness k → ℕ) :
    leastCount count ≠ ⊤ ↔ Nonempty (DiskWitness k) := ENat.iInf_natCast_ne_top

theorem leastCount_eq_top_iff {k : Knot} (count : DiskWitness k → ℕ) :
    leastCount count = ⊤ ↔ IsEmpty (DiskWitness k) := by
  rw [← not_nonempty_iff, ← leastCount_ne_top_iff count]
  exact not_not.symm

/-- Well-ordering gives an actual minimizing disk whenever any disk exists. -/
theorem exists_minimizer {k : Knot} (count : DiskWitness k → ℕ)
    (h : Nonempty (DiskWitness k)) :
    ∃ d : DiskWitness k, (count d : ℕ∞) = leastCount count := by
  let := h
  exact ENat.exists_eq_iInf (fun d : DiskWitness k => (count d : ℕ∞))

theorem leastCount_le_nat_iff {k : Knot} (count : DiskWitness k → ℕ) (n : ℕ) :
    leastCount count ≤ (n : ℕ∞) ↔ ∃ d, count d ≤ n := by
  constructor
  · intro hn
    have hf : leastCount count ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) hn
    obtain ⟨d, hd⟩ := exists_minimizer count ((leastCount_ne_top_iff count).mp hf)
    rw [← hd] at hn
    exact ⟨d, ENat.natCast_le_natCast.mp hn⟩
  · rintro ⟨d, hd⟩
    exact (leastCount_le count d).trans (ENat.natCast_le_natCast.mpr hd)

theorem leastCount_eq_nat_iff {k : Knot} (count : DiskWitness k → ℕ) (n : ℕ) :
    leastCount count = (n : ℕ∞) ↔
      (∃ d, count d = n) ∧ ∀ d, n ≤ count d := by
  rw [leastCount, ENat.iInf_eq_natCast_iff]
  simp only [ENat.natCast_inj, ENat.natCast_le_natCast]

theorem leastCount_mono {k : Knot} (f g : DiskWitness k → ℕ)
    (h : ∀ d, f d ≤ g d) : leastCount f ≤ leastCount g := by
  apply le_iInf
  intro d
  exact (leastCount_le f d).trans (ENat.natCast_le_natCast.mpr (h d))

/-- Minimize actual positive double images over all representatives of a knot. -/
def collaredPositiveClaspCost (k : Knot) : ℕ∞ :=
  leastCount (fun d : DiskWitness k => positiveDoublePointCount d.disk)

/-- Minimize actual total double images over the same actual disks. -/
def collaredClaspCost (k : Knot) : ℕ∞ :=
  leastCount (fun d : DiskWitness k => totalDoublePointCount d.disk)

/-- The signed/unsigned comparison follows from actual finite point sets. -/
theorem collaredPositiveClaspCost_le_collaredClaspCost (k : Knot) :
    collaredPositiveClaspCost k ≤ collaredClaspCost k :=
  leastCount_mono _ _ (fun d => positiveDoublePointCount_le_total d.disk)

theorem positiveCost_le_of_disk {k : Knot} (K : Representative)
    (hK : mk K = k) (d : ImmersedDisk K) :
    collaredPositiveClaspCost k ≤ (positiveDoublePointCount d : ℕ∞) :=
  leastCount_le _ ⟨K, hK, d⟩

theorem totalCost_le_of_disk {k : Knot} (K : Representative)
    (hK : mk K = k) (d : ImmersedDisk K) :
    collaredClaspCost k ≤ (totalDoublePointCount d : ℕ∞) :=
  leastCount_le _ ⟨K, hK, d⟩

/-- This does not assume invariance of a parametrized disk model: its domain
already ranges over every representative in the existing ambient knot class. -/
theorem positiveCost_ambient_invariant {K L : Representative} (h : AmbientEquiv K L) :
    collaredPositiveClaspCost (mk K) = collaredPositiveClaspCost (mk L) :=
  congrArg collaredPositiveClaspCost ((mk_eq_mk_iff K L).mpr h)

theorem totalCost_ambient_invariant {K L : Representative} (h : AmbientEquiv K L) :
    collaredClaspCost (mk K) = collaredClaspCost (mk L) :=
  congrArg collaredClaspCost ((mk_eq_mk_iff K L).mpr h)

theorem positiveCost_ne_top_iff (k : Knot) :
    collaredPositiveClaspCost k ≠ ⊤ ↔
      ∃ K : Representative, mk K = k ∧ Nonempty (ImmersedDisk K) := by
  rw [collaredPositiveClaspCost, leastCount_ne_top_iff]
  constructor
  · rintro ⟨d⟩
    exact ⟨d.representative, d.knot_eq, ⟨d.disk⟩⟩
  · rintro ⟨K, hK, ⟨d⟩⟩
    exact ⟨⟨K, hK, d⟩⟩

theorem totalCost_ne_top_iff (k : Knot) :
    collaredClaspCost k ≠ ⊤ ↔
      ∃ K : Representative, mk K = k ∧ Nonempty (ImmersedDisk K) := by
  rw [collaredClaspCost, leastCount_ne_top_iff]
  constructor
  · rintro ⟨d⟩
    exact ⟨d.representative, d.knot_eq, ⟨d.disk⟩⟩
  · rintro ⟨K, hK, ⟨d⟩⟩
    exact ⟨⟨K, hK, d⟩⟩

theorem positiveCost_le_nat_iff (k : Knot) (n : ℕ) :
    collaredPositiveClaspCost k ≤ (n : ℕ∞) ↔
      ∃ K : Representative, ∃ _hK : mk K = k,
        ∃ d : ImmersedDisk K, positiveDoublePointCount d ≤ n := by
  rw [collaredPositiveClaspCost, leastCount_le_nat_iff]
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d.representative, d.knot_eq, d.disk, hd⟩
  · rintro ⟨K, hK, d, hd⟩
    exact ⟨⟨K, hK, d⟩, hd⟩

theorem totalCost_le_nat_iff (k : Knot) (n : ℕ) :
    collaredClaspCost k ≤ (n : ℕ∞) ↔
      ∃ K : Representative, ∃ _hK : mk K = k,
        ∃ d : ImmersedDisk K, totalDoublePointCount d ≤ n := by
  rw [collaredClaspCost, leastCount_le_nat_iff]
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d.representative, d.knot_eq, d.disk, hd⟩
  · rintro ⟨K, hK, d, hd⟩
    exact ⟨⟨K, hK, d⟩, hd⟩

/-- A lower bound for every actual disk descends to the extended infimum,
including the empty case; finiteness is established by a separate upper disk. -/
theorem le_positiveCost_iff (k : Knot) (n : ℕ∞) :
    n ≤ collaredPositiveClaspCost k ↔
      ∀ (K : Representative), mk K = k → ∀ d : ImmersedDisk K,
        n ≤ (positiveDoublePointCount d : ℕ∞) := by
  rw [collaredPositiveClaspCost, le_leastCount_iff]
  constructor
  · intro h K hK d
    exact h ⟨K, hK, d⟩
  · intro h d
    exact h d.representative d.knot_eq d.disk

theorem le_totalCost_iff (k : Knot) (n : ℕ∞) :
    n ≤ collaredClaspCost k ↔
      ∀ (K : Representative), mk K = k → ∀ d : ImmersedDisk K,
        n ≤ (totalDoublePointCount d : ℕ∞) := by
  rw [collaredClaspCost, le_leastCount_iff]
  constructor
  · intro h K hK d
    exact h ⟨K, hK, d⟩
  · intro h d
    exact h d.representative d.knot_eq d.disk


/-- The actual linear disk, not an assumed existence certificate, anchors both costs. -/
@[simp] theorem positiveCost_unknot : collaredPositiveClaspCost unknot = 0 := by
  have h : collaredPositiveClaspCost unknot ≤ (0 : ℕ∞) := by
    simpa only [Family.StandardUnknotDisk.standardUnknotDisk_positiveDoublePointCount,
      Nat.cast_zero] using
      (positiveCost_le_of_disk unknotRepresentative (k := unknot) rfl
        Family.StandardUnknotDisk.standardUnknotDisk)
  exact le_antisymm h zero_le

@[simp] theorem totalCost_unknot : collaredClaspCost unknot = 0 := by
  have h : collaredClaspCost unknot ≤ (0 : ℕ∞) := by
    simpa only [Family.StandardUnknotDisk.standardUnknotDisk_totalDoublePointCount,
      Nat.cast_zero] using
      (totalCost_le_of_disk unknotRepresentative (k := unknot) rfl
        Family.StandardUnknotDisk.standardUnknotDisk)
  exact le_antisymm h zero_le

end KnotHolonomy.Geometry.ClaspNumber
