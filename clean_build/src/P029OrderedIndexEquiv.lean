import P022SelectedOrdered

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Ordered
open SC20Actual SC01 DR01 GC01 AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059
open P022SelectedOrdered P009Applications P009Relative
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
open DR02RelativeWeightRestriction DR02ActualRelativeHorizontal
attribute [local irreducible] rawSelected

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

local notation "Label" => P023DR04Labels.Label x d n hn raw
local notation "Labels" => Fin (count x d n hn raw)
local instance : LinearOrder Label := slotOrder x d n hn raw
attribute [local instance] Classical.propDecidable

theorem indexSet_card {k : ℕ} (l : actualOrderedLabels (ι:=Labels) k) :
    (indexSet x d n hn raw l).card = k := by
  simp only [indexSet, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The unique increasing enumeration of the original label finset,
transported through the already fixed P022 ordered carrier. -/
def orderedLabelsOfIndexSet {k : ℕ} (s : Finset Label) (hs : s.card = k) :
    actualOrderedLabels (ι:=Labels) k :=
  (s.orderEmbOfFin hs).trans (labelEquiv x d n hn raw).symm.toOrderEmbedding

theorem orderedLabelsOfIndexSet_apply {k : ℕ} (s : Finset Label) (hs : s.card = k)
    (j : Fin k) :
    labelEquiv x d n hn raw (orderedLabelsOfIndexSet x d n hn raw s hs j) =
      s.orderEmbOfFin hs j :=
  (labelEquiv x d n hn raw).apply_symm_apply _

theorem indexSet_orderedLabelsOfIndexSet {k : ℕ} (s : Finset Label) (hs : s.card = k) :
    indexSet x d n hn raw (orderedLabelsOfIndexSet x d n hn raw s hs) = s := by
  ext a
  rw [mem_indexSet]
  simp only [orderedLabelsOfIndexSet_apply]
  change a ∈ Set.range (s.orderEmbOfFin hs) ↔ a ∈ s
  rw [Finset.range_orderEmbOfFin]
  rfl

theorem orderedLabelsOfIndexSet_indexSet {k : ℕ}
    (l : actualOrderedLabels (ι:=Labels) k) :
    orderedLabelsOfIndexSet x d n hn raw (indexSet x d n hn raw l)
      (indexSet_card x d n hn raw l) = l := by
  have hu : l.trans (labelEquiv x d n hn raw).toOrderEmbedding =
      (indexSet x d n hn raw l).orderEmbOfFin (indexSet_card x d n hn raw l) := by
    apply Finset.orderEmbOfFin_unique'
    intro j
    exact (mem_indexSet x d n hn raw l _).mpr ⟨j,rfl⟩
  unfold orderedLabelsOfIndexSet
  rw [← hu]
  apply DFunLike.ext
  intro j
  exact (labelEquiv x d n hn raw).symm_apply_apply (l j)

/-- Exact equality of the two finite cell index types, including degree zero. -/
def orderedLabelsIndexSetEquiv (k : ℕ) :
    actualOrderedLabels (ι:=Labels) k ≃ {s : Finset Label // s.card = k} where
  toFun l := ⟨indexSet x d n hn raw l, indexSet_card x d n hn raw l⟩
  invFun s := orderedLabelsOfIndexSet x d n hn raw s.val s.property
  left_inv l := orderedLabelsOfIndexSet_indexSet x d n hn raw l
  right_inv s := Subtype.ext (indexSet_orderedLabelsOfIndexSet x d n hn raw s.val s.property)

theorem indexSet_injective (k : ℕ) :
    Function.Injective (indexSet x d n hn raw (k:=k)) := by
  intro l m h
  apply (orderedLabelsIndexSetEquiv x d n hn raw k).injective
  exact Subtype.ext h

theorem indexSet_surjective {k : ℕ} (s : Finset Label) (hs : s.card = k) :
    ∃ l : actualOrderedLabels (ι:=Labels) k, indexSet x d n hn raw l = s :=
  ⟨orderedLabelsOfIndexSet x d n hn raw s hs,
    indexSet_orderedLabelsOfIndexSet x d n hn raw s hs⟩

/-- Position in the original slot ordering. -/
def orderedLabelPosition {k : ℕ} (s : Finset Label) (hs : s.card = k)
    (a : Label) (ha : a ∈ s) : Fin k :=
  (s.orderIsoOfFin hs).symm ⟨a,ha⟩

theorem orderedLabelPosition_readback {k : ℕ} (s : Finset Label) (hs : s.card = k)
    (a : Label) (ha : a ∈ s) :
    labelEquiv x d n hn raw
      (orderedLabelsOfIndexSet x d n hn raw s hs
        (orderedLabelPosition x d n hn raw s hs a ha)) = a := by
  rw [orderedLabelsOfIndexSet_apply]
  exact congrArg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply ⟨a,ha⟩)

theorem card_erase_orderedLabel {k : ℕ} (s : Finset Label) (hs : s.card = k+1)
    (a : Label) (ha : a ∈ s) : (s.erase a).card = k := by
  rw [Finset.card_erase_of_mem ha, hs]
  exact Nat.add_sub_cancel k 1

/-- Deleting an original label is exactly deleting its position in the
fixed increasing enumeration; no geometric labels are identified. -/
theorem orderedLabelsOfIndexSet_erase {k : ℕ}
    (s : Finset Label) (hs : s.card = k+1) (a : Label) (ha : a ∈ s) :
    actualDeleteLabel (orderedLabelsOfIndexSet x d n hn raw s hs)
      (orderedLabelPosition x d n hn raw s hs a ha) =
    orderedLabelsOfIndexSet x d n hn raw (s.erase a)
      (card_erase_orderedLabel x d n hn raw s hs a ha) := by
  apply indexSet_injective x d n hn raw k
  rw [deletion_readback, indexSet_orderedLabelsOfIndexSet,
    indexSet_orderedLabelsOfIndexSet, orderedLabelPosition_readback]

theorem orderedLabelPosition_rank {k : ℕ}
    (s : Finset Label) (hs : s.card = k+1) (a : Label) (ha : a ∈ s) :
    (s.filter (fun b => b < a)).card =
      (orderedLabelPosition x d n hn raw s hs a ha).val := by
  have h := rank_readback x d n hn raw
    (orderedLabelsOfIndexSet x d n hn raw s hs)
    (orderedLabelPosition x d n hn raw s hs a ha)
  rw [indexSet_orderedLabelsOfIndexSet, orderedLabelPosition_readback] at h
  exact h

theorem orderedLabelPosition_slotSign {k : ℕ}
    (s : Finset Label) (hs : s.card = k+1) (a : Label) (ha : a ∈ s) :
    slotSign s a = (-1 : ℝ) ^ (orderedLabelPosition x d n hn raw s hs a ha).val := by
  have h := slotSign_readback x d n hn raw
    (orderedLabelsOfIndexSet x d n hn raw s hs)
    (orderedLabelPosition x d n hn raw s hs a ha)
  rw [indexSet_orderedLabelsOfIndexSet, orderedLabelPosition_readback] at h
  exact h

theorem orderedLabelPosition_complex_slotSign {k : ℕ}
    (s : Finset Label) (hs : s.card = k+1) (a : Label) (ha : a ∈ s) :
    (slotSign s a : ℂ) =
      ((-1 : ℤ) ^ (orderedLabelPosition x d n hn raw s hs a ha).val : ℂ) := by
  have h := complex_slotSign_readback x d n hn raw
    (orderedLabelsOfIndexSet x d n hn raw s hs)
    (orderedLabelPosition x d n hn raw s hs a ha)
  rw [indexSet_orderedLabelsOfIndexSet, orderedLabelPosition_readback] at h
  exact h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Ordered
