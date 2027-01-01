import P029OrderedIndexEquiv
import P029HomogeneousProductLaws
import P029FiniteConeComparison

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

universe v

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Ordered
open AD05H1051 AD05T1059 P022SelectedOrdered
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DR02RelativeWeightedOpenExtension DR02OriginalRelativeZeroActualConsumer
attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "L" => P023DR04Labels.Label x d n hn raw
local notation "Labels" => Fin (count x d n hn raw)

variable (C : ℕ → Finset (P023DR04Labels.Label x d n hn raw) → Type v)
  [∀ q s, AddCommGroup (C q s)] [∀ q s, Module ℂ (C q s)]
variable (dC : ∀ s q, C q s →ₗ[ℂ] C (q+1) s)
variable (δ : ∀ N,
  P029Homogeneous.Total (P023DR04Labels.Label x d n hn raw) C N →ₗ[ℂ]
    P029Homogeneous.Total (P023DR04Labels.Label x d n hn raw) C (N+1))

/-- The verified ordered diagonal rules imply the literal leading-column
rule on the whole original positive product, by exact homogeneous cuts. -/
theorem leadingFromDiagonal
    (hvertical : ∀ (N : ℕ) (f : P029Homogeneous.Total L C N) (a : actualDiagonal N),
      (∀ q s, s.card<a.val.1+1 → f.val.val q s=0) →
      ∀ l : actualOrderedLabels (ι:=Labels) (a.val.1+1),
      (δ N f).val.val (a.val.2+1) (indexSet x d n hn raw l) =
        dC (indexSet x d n hn raw l) a.val.2
          (f.val.val a.val.2 (indexSet x d n hn raw l)))
    (hzero : ∀ (N : ℕ) (f : P029Homogeneous.Total L C N) (b : actualDiagonal (N+1)),
      b.val.2=0 → (∀ q s, s.card<b.val.1+1 → f.val.val q s=0) →
      ∀ l : actualOrderedLabels (ι:=Labels) (b.val.1+1),
      (δ N f).val.val b.val.2 (indexSet x d n hn raw l)=0) :
    P029Homogeneous.Leading L C dC (P029Homogeneous.differentialFromGraded L C δ) := by
  intro f s hlow
  by_cases hs : s=∅
  · subst s
    constructor
    · exact (P029Homogeneous.differentialFromGraded L C δ f).property 0
    · intro q
      rw [f.property q, map_zero]
      exact (P029Homogeneous.differentialFromGraded L C δ f).property (q+1)
  have hcardpos : 0<s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
  have hcard : s.card=(s.card-1)+1 := by omega
  let l := orderedLabelsOfIndexSet x d n hn raw s hcard
  have hcut (N : ℕ) : ∀ q t, t.card<s.card →
      (P029Homogeneous.homogeneousProductEquiv L C f N).val.val q t=0 := by
    intro q t ht
    rw [P029Homogeneous.homogeneousProductEquiv_apply]
    split
    · exact hlow q t ht
    · rfl
  constructor
  · by_cases hs1 : s.card=1
    · exact P029Homogeneous.differentialFromGraded_degree_one L C δ f 0 s (by omega)
    · let N := s.card-2
      let b : actualDiagonal (N+1) := ⟨(s.card-1,0),by dsimp [N]; omega⟩
      rw [P029Homogeneous.differentialFromGraded_component L C δ f N 0 s (by dsimp [N]; omega)]
      have h := hzero N (P029Homogeneous.homogeneousProductEquiv L C f N) b rfl
        (by intro q t ht; exact hcut N q t (by change t.card<s.card-1+1 at ht; omega)) l
      change (δ N (P029Homogeneous.homogeneousProductEquiv L C f N)).val.val 0
        (indexSet x d n hn raw (orderedLabelsOfIndexSet x d n hn raw s hcard))=0 at h
      rw [indexSet_orderedLabelsOfIndexSet] at h
      exact h
  · intro q
    let N := q+s.card-1
    let a : actualDiagonal N := ⟨(s.card-1,q),by dsimp [N]; omega⟩
    rw [P029Homogeneous.differentialFromGraded_component L C δ f N (q+1) s (by dsimp [N]; omega)]
    have h := hvertical N (P029Homogeneous.homogeneousProductEquiv L C f N) a
      (by intro k t ht; exact hcut N k t (by change t.card<s.card-1+1 at ht; omega)) l
    change (δ N (P029Homogeneous.homogeneousProductEquiv L C f N)).val.val (q+1)
      (indexSet x d n hn raw (orderedLabelsOfIndexSet x d n hn raw s hcard)) =
      dC (indexSet x d n hn raw (orderedLabelsOfIndexSet x d n hn raw s hcard)) q
        ((P029Homogeneous.homogeneousProductEquiv L C f N).val.val q
          (indexSet x d n hn raw (orderedLabelsOfIndexSet x d n hn raw s hcard))) at h
    rw [indexSet_orderedLabelsOfIndexSet, P029Homogeneous.homogeneousProductEquiv_apply,
      if_pos (by dsimp [N]; omega)] at h
    exact h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Ordered
