import P023DR04SelectionReadback
import P009RelativeApplications
import DR02ActualRelativeHorizontal
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

open Set Function CategoryTheory CategoryTheory.Limits Opposite Manifold
open scoped Topology ContDiff Manifold Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P022SelectedOrdered
open SC20Actual SC01 DR01 GC01 AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059
open P009Applications P009Relative
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace
open SourceCapBranchedCarrier SourceCapFilledSmoothManifold
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
open DR02RelativeWeightRestriction DR02ActualRelativeHorizontal

attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

local notation "Label" => P023DR04Labels.Label x d n hn raw
local notation "P" => rawSelected x d n hn raw
local notation "copy₁" => GC01.inclusion (actualBoundary x d n hn) true

local instance : LinearOrder Label := slotOrder x d n hn raw

/-- The finite label carrier is the original DR02 partition-label subtype.
No geometric centers are deduplicated in this enumeration. -/
def count : ℕ := Fintype.card Label

def labelEquiv : Fin (count x d n hn raw) ≃o Label :=
  Fintype.orderIsoFinOfCardEq Label rfl

/-- The original one-label pullback opens, enumerated in their original order. -/
def cover (i : Fin (count x d n hn raw)) : Set (SC01.Filled x d n) :=
  W x d n hn raw {labelEquiv x d n hn raw i}

theorem cover_open (i : Fin (count x d n hn raw)) : IsOpen (cover x d n hn raw i) :=
  (W x d n hn raw {labelEquiv x d n hn raw i}).isOpen

theorem mem_W (s : Finset Label) (z : SC01.Filled x d n) :
    z ∈ W x d n hn raw s ↔
      ∀ i ∈ s, copy₁ z ∈ (P).S ((P).partition.index i).val := by
  constructor
  · intro hz i hi
    exact mem_iInter₂.mp hz i hi
  · intro hz
    exact mem_iInter₂.mpr hz

/-- Coverage comes from the already selected original partition's unity and
subordination laws, with no new good-cover choice. -/
theorem cover_covers : ⋃ i, cover x d n hn raw i = univ := by
  classical
  apply Set.eq_univ_of_forall
  intro z
  by_contra hz
  have hnone : ∀ i, z ∉ cover x d n hn raw i := by simpa only [mem_iUnion, not_exists] using hz
  have hzero : ∀ p ∈ (P).partition.labels, (P).partition.weight p (copy₁ z) = 0 := by
    intro p hp
    by_contra hw
    let a : Label := ⟨p,hp⟩
    obtain ⟨i,hi⟩ := (labelEquiv x d n hn raw).surjective a
    apply hnone i
    apply (mem_W x d n hn raw _ z).mpr
    intro b hb
    have hb' : b = a := by simpa only [Finset.mem_singleton, hi] using hb
    subst b
    exact (P).partition.subordinate a (subset_closure hw)
  have hu := (P).partition.unity (copy₁ z) (show copy₁ z ∈ Set.range copy₁ from ⟨z,rfl⟩)
  rw [Finset.sum_eq_zero hzero] at hu
  exact zero_ne_one hu

/-- The exact original label set corresponding to an increasing tuple. -/
def indexSet {k : ℕ} (l : actualOrderedLabels (ι:=Fin (count x d n hn raw)) k) : Finset Label :=
  Finset.univ.map (l.trans (labelEquiv x d n hn raw).toOrderEmbedding).toEmbedding

theorem mem_indexSet {k : ℕ} (l : actualOrderedLabels (ι:=Fin (count x d n hn raw)) k)
    (a : Label) : a ∈ indexSet x d n hn raw l ↔ ∃ j, labelEquiv x d n hn raw (l j) = a := by
  simp only [indexSet, Finset.mem_map, Finset.mem_univ, true_and]
  rfl

theorem indexSet_nonempty {k : ℕ}
    (l : actualOrderedLabels (ι:=Fin (count x d n hn raw)) (k+1)) :
    (indexSet x d n hn raw l).Nonempty := by
  exact ⟨_, (mem_indexSet x d n hn raw l _).mpr ⟨0,rfl⟩⟩

/-- P009's actual ordered cell is literally DR02's W for the same labels. -/
theorem intersection_readback {k : ℕ}
    (l : actualOrderedLabels (ι:=Fin (count x d n hn raw)) k) :
    actualLabelIntersection (cover x d n hn raw) l =
      (W x d n hn raw (indexSet x d n hn raw l) : Set (SC01.Filled x d n)) := by
  ext z
  change (∀ j, z ∈ cover x d n hn raw (l j)) ↔ _
  constructor
  · intro hz
    apply (mem_W x d n hn raw _ z).mpr
    intro a ha
    obtain ⟨j,rfl⟩ := (mem_indexSet x d n hn raw l a).mp ha
    exact (mem_W x d n hn raw _ z).mp (hz j) _ (Finset.mem_singleton_self _)
  · intro hz j
    have hz' := (mem_W x d n hn raw _ z).mp hz
    apply (mem_W x d n hn raw _ z).mpr
    intro a ha
    have ha' : a = labelEquiv x d n hn raw (l j) := Finset.mem_singleton.mp ha
    subst a
    exact hz' _ ((mem_indexSet x d n hn raw l _).mpr ⟨j,rfl⟩)

/-- Deletion acts on original labels before passing to geometric centers. -/
theorem deletion_readback {k : ℕ}
    (l : actualOrderedLabels (ι:=Fin (count x d n hn raw)) (k+1)) (j : Fin (k+1)) :
    indexSet x d n hn raw (actualDeleteLabel l j) =
      (indexSet x d n hn raw l).erase (labelEquiv x d n hn raw (l j)) := by
  classical
  ext a
  rw [Finset.mem_erase, mem_indexSet, mem_indexSet]
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨?_,⟨j.succAbove i,rfl⟩⟩
    intro he
    have he' := l.injective ((labelEquiv x d n hn raw).injective he)
    exact Fin.succAbove_ne j i he'
  · rintro ⟨hne,i,hi⟩
    have hij : i ≠ j := by
      intro h
      subst i
      exact hne hi.symm
    obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq hij
    refine ⟨b,?_⟩
    change labelEquiv x d n hn raw (l (j.succAbove b)) = a
    rw [hb]
    exact hi

/-- The same actual restriction direction after deleting a label. -/
theorem face_open_readback {k : ℕ}
    (l : actualOrderedLabels (ι:=Fin (count x d n hn raw)) (k+1)) (j : Fin (k+1)) :
    W x d n hn raw (indexSet x d n hn raw l) ≤
      W x d n hn raw (indexSet x d n hn raw (actualDeleteLabel l j)) := by
  rw [deletion_readback]
  exact actual_W_anti x d n hn raw (Finset.erase_subset _ _)

/-- The rank of the deleted original label equals its Fin position. This
identifies the exponent used by both original alternating face conventions. -/
theorem rank_readback {k : ℕ}
    (l : actualOrderedLabels (ι:=Fin (count x d n hn raw)) (k+1)) (j : Fin (k+1)) :
    ((indexSet x d n hn raw l).filter
      (fun a => a < labelEquiv x d n hn raw (l j))).card = j.val := by
  classical
  let e := (l.trans (labelEquiv x d n hn raw).toOrderEmbedding).toEmbedding
  have he : (indexSet x d n hn raw l).filter
      (fun a => a < labelEquiv x d n hn raw (l j)) = (Finset.Iio j).map e := by
    ext a
    rw [Finset.mem_filter, mem_indexSet, Finset.mem_map]
    constructor
    · rintro ⟨⟨i,rfl⟩,hi⟩
      refine ⟨i,?_,rfl⟩
      exact Finset.mem_Iio.mpr (l.lt_iff_lt.mp ((labelEquiv x d n hn raw).lt_iff_lt.mp hi))
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,rfl⟩,(labelEquiv x d n hn raw).lt_iff_lt.mpr
        (l.lt_iff_lt.mpr (Finset.mem_Iio.mp hi))⟩
  rw [he, Finset.card_map, Fin.card_Iio]

theorem alternating_sign_readback {k : ℕ}
    (l : actualOrderedLabels (ι:=Fin (count x d n hn raw)) (k+1)) (j : Fin (k+1)) :
    (-1 : ℤ) ^ ((indexSet x d n hn raw l).filter
      (fun a => a < labelEquiv x d n hn raw (l j))).card = (-1 : ℤ) ^ j.val := by
  rw [rank_readback]

/-- Literal DR02 slotSign for the same original ordered label set. -/
theorem slotSign_readback {k : ℕ}
    (l : actualOrderedLabels (ι:=Fin (count x d n hn raw)) (k+1)) (j : Fin (k+1)) :
    slotSign (indexSet x d n hn raw l) (labelEquiv x d n hn raw (l j)) =
      (-1 : ℝ) ^ j.val := by
  unfold slotSign
  rw [rank_readback]

theorem complex_slotSign_readback {k : ℕ}
    (l : actualOrderedLabels (ι:=Fin (count x d n hn raw)) (k+1)) (j : Fin (k+1)) :
    (slotSign (indexSet x d n hn raw l) (labelEquiv x d n hn raw (l j)) : ℂ) =
      ((-1 : ℤ) ^ j.val : ℂ) := by
  rw [slotSign_readback]
  push_cast
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P022SelectedOrdered
