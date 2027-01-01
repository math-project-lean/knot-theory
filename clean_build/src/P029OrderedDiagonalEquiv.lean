import P029OrderedIndexEquiv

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
open AD05H1051 AD05T1059 P022SelectedOrdered
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DR02RelativeWeightedOpenExtension

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

local notation "Label" => P023DR04Labels.Label x d n hn raw
local notation "Labels" => Fin (count x d n hn raw)

/-- Positive original DR02 cells of total grade N+1. The empty cell has
already been removed by the original positive-total condition. -/
abbrev OriginalPositiveCell (N : ℕ) :=
  {b : ℕ × Finset Label // b.2.Nonempty ∧ b.1 + b.2.card = N+1}

abbrev OrderedDiagonalCell (N : ℕ) :=
  Σ a : actualDiagonal N, actualOrderedLabels (ι:=Labels) (a.val.1+1)

def orderedDiagonalToOriginal (N : ℕ) :
    OrderedDiagonalCell x d n hn raw N → OriginalPositiveCell x d n hn raw N :=
  fun ⟨a,l⟩ => ⟨(a.val.2,indexSet x d n hn raw l),
    indexSet_nonempty x d n hn raw l, by
      rw [indexSet_card]
      have h := a.property
      omega⟩

theorem orderedDiagonalToOriginal_injective (N : ℕ) :
    Function.Injective (orderedDiagonalToOriginal x d n hn raw N) := by
  rintro ⟨a,l⟩ ⟨b,m⟩ h
  have hq : a.val.2 = b.val.2 := congrArg (fun t => t.val.1) h
  have hs : indexSet x d n hn raw l = indexSet x d n hn raw m :=
    congrArg (fun t => t.val.2) h
  have hp : a.val.1 = b.val.1 := by
    have hc := congrArg Finset.card hs
    rw [indexSet_card, indexSet_card] at hc
    omega
  have hab : a = b := Subtype.ext (Prod.ext hp hq)
  subst b
  have hlm := indexSet_injective x d n hn raw (a.val.1+1) hs
  subst m
  rfl

theorem orderedDiagonalToOriginal_surjective (N : ℕ) :
    Function.Surjective (orderedDiagonalToOriginal x d n hn raw N) := by
  rintro ⟨⟨q,s⟩, hs, hdeg⟩
  change q+s.card=N+1 at hdeg
  have hcardpos : 0 < s.card := Finset.card_pos.mpr hs
  have hcard : s.card = (s.card-1)+1 := by omega
  let a : actualDiagonal N := ⟨(s.card-1,q), by change s.card-1+q=N; omega⟩
  refine ⟨⟨a,orderedLabelsOfIndexSet x d n hn raw s hcard⟩,?_⟩
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact indexSet_orderedLabelsOfIndexSet x d n hn raw s hcard

/-- This equivalence proves that restricting the original positive pure
array to AD05's finite diagonal loses no cell and duplicates no cell. -/
def orderedDiagonalIndexEquiv (N : ℕ) :
    OrderedDiagonalCell x d n hn raw N ≃ OriginalPositiveCell x d n hn raw N :=
  Equiv.ofBijective (orderedDiagonalToOriginal x d n hn raw N)
    ⟨orderedDiagonalToOriginal_injective x d n hn raw N,
      orderedDiagonalToOriginal_surjective x d n hn raw N⟩

@[simp] theorem orderedDiagonalIndexEquiv_apply (N : ℕ)
    (a : actualDiagonal N) (l : actualOrderedLabels (ι:=Labels) (a.val.1+1)) :
    (orderedDiagonalIndexEquiv x d n hn raw N ⟨a,l⟩).val =
      (a.val.2,indexSet x d n hn raw l) := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Ordered
