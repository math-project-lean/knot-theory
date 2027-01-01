import P029AbsoluteTotal
import P029OrderedIndexEquiv

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16384
open Set Function CategoryTheory CategoryTheory.Limits
open scoped BigOperators Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029OrderedForms
open SC01 DR01 GC01 AD05H1051
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier DR02OriginalRelativeZeroActualConsumer
open DR02RelativeWeightedOpenExtension DR02RelativeWeightRestriction DR02ActualRelativeHorizontal
open DR02ActualOrdinaryWeighted DR02ActualOrdinaryHorizontal P022SelectedOrdered
attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "L" => P023DR04Labels.Label x d n hn raw
local notation "Labels" => Fin (count x d n hn raw)
local instance : LinearOrder L := slotOrder x d n hn raw
@[instance_reducible] local instance : DecidableEq L :=
  letI : DecidableEq (Double (actualBoundary x d n hn)) := Classical.decEq _
  fun a b => a.instDecidableEq b
local instance (V : TopologicalSpace.Opens (Filled x d n)) : ∀ q, AddCommGroup (localForms x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (Filled x d n)) : ∀ q, Module ℂ (localForms x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (Filled x d n)) : ∀ q, AddCommGroup (localRelative x d n hn V q) := fun _ => inferInstance
local instance (V : TopologicalSpace.Opens (Filled x d n)) : ∀ q, Module ℂ (localRelative x d n hn V q) := fun _ => inferInstance

/-- Reindex the unchanged finite slot sum by its original increasing order. -/
theorem sum_labels {M : Type*} [AddCommMonoid M] {k : ℕ}
    (l : actualOrderedLabels (ι:=Labels) k) (f : L → M)
    (hz : ∀ i, i ∉ indexSet x d n hn raw l → f i = 0) :
    (∑ i, f i) = ∑ j : Fin k, f (labelEquiv x d n hn raw (l j)) := by
  calc
    (∑ i, f i) = ∑ i ∈ indexSet x d n hn raw l, f i := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hz i hi)
    _ = _ := by rw [indexSet,Finset.sum_map]; rfl

theorem slotSign_erase (s : Finset L) (i : L) : slotSign (s.erase i) i = slotSign s i := by
  have he : (s.erase i).filter (fun j => j < i) = s.filter (fun j => j < i) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_erase]
    constructor
    · intro h; exact ⟨h.1.2,h.2⟩
    · intro h; exact ⟨⟨ne_of_lt h.2,h.1⟩,h.2⟩
  unfold slotSign
  rw [he]

theorem ordinaryPull_source_eq (q : ℕ) (a : AbsFamily x d n hn raw q)
    (s b c : Finset L) (hb : W x d n hn raw s ≤ W x d n hn raw b)
    (hc : W x d n hn raw s ≤ W x d n hn raw c) (he : b=c) :
    ordinaryPull x d n hn hb q (a b) = ordinaryPull x d n hn hc q (a c) := by
  subst c
  rfl

theorem relPull_source_eq (q : ℕ) (a : Family x d n hn raw q)
    (s b c : Finset L) (hb : W x d n hn raw s ≤ W x d n hn raw b)
    (hc : W x d n hn raw s ≤ W x d n hn raw c) (he : b=c) :
    relPull x d n hn hb q (a b) = relPull x d n hn hc q (a c) := by
  subst c
  rfl

theorem absolute_ordered (p q : ℕ) (a : AbsFamily x d n hn raw q)
    (l : actualOrderedLabels (ι:=Labels) (p+2)) :
    absDelta x d n hn raw q a (indexSet x d n hn raw l) =
      ∑ j : Fin (p+2), (((-1 : ℤ)^j.val : ℂ)) •
        ordinaryPull x d n hn (face_open_readback x d n hn raw l j) q
          (a (indexSet x d n hn raw (actualDeleteLabel l j))) := by
  rw [P029Absolute.absDelta_apply]
  rw [sum_labels x d n hn raw l
    (fun i => absUpward x d n hn raw q i a (indexSet x d n hn raw l))
    (fun i hi => P029Absolute.upward_no x d n hn raw q i _ hi a)]
  apply Finset.sum_congr rfl
  intro j _
  rw [P029Absolute.upward_yes x d n hn raw q _ _
    ((mem_indexSet x d n hn raw l _).mpr ⟨j,rfl⟩),slotSign_erase,
    complex_slotSign_readback]
  apply congrArg (fun z => (((-1 : ℤ)^j.val : ℂ)) • z)
  exact ordinaryPull_source_eq x d n hn raw q a _ _ _ _ _
    (deletion_readback x d n hn raw l j).symm

theorem relative_upward_yes (q : ℕ) (i : L) (s : Finset L) (hi : i ∈ s)
    (a : Family x d n hn raw q) :
    upward x d n hn raw q i a s =
      (slotSign (s.erase i) i : ℂ) •
        relPull x d n hn (actual_W_anti x d n hn raw (Finset.erase_subset i s)) q
          (a (s.erase i)) := by
  simp only [upward,LinearMap.pi_apply,if_pos hi,LinearMap.smul_apply,
    LinearMap.comp_apply,LinearMap.proj_apply]

theorem relative_upward_no (q : ℕ) (i : L) (s : Finset L) (hi : i ∉ s)
    (a : Family x d n hn raw q) : upward x d n hn raw q i a s = 0 := by
  simp only [upward,LinearMap.pi_apply,if_neg hi,LinearMap.zero_apply]

theorem relative_delta_apply (q : ℕ) (a : Family x d n hn raw q) (s : Finset L) :
    delta x d n hn raw q a s = ∑ i, upward x d n hn raw q i a s := by
  simp only [delta,LinearMap.sum_apply,Finset.sum_apply]

theorem relative_ordered (p q : ℕ) (a : Family x d n hn raw q)
    (l : actualOrderedLabels (ι:=Labels) (p+2)) :
    delta x d n hn raw q a (indexSet x d n hn raw l) =
      ∑ j : Fin (p+2), (((-1 : ℤ)^j.val : ℂ)) •
        relPull x d n hn (face_open_readback x d n hn raw l j) q
          (a (indexSet x d n hn raw (actualDeleteLabel l j))) := by
  rw [relative_delta_apply]
  rw [sum_labels x d n hn raw l
    (fun i => upward x d n hn raw q i a (indexSet x d n hn raw l))
    (fun i hi => relative_upward_no x d n hn raw q i _ hi a)]
  apply Finset.sum_congr rfl
  intro j _
  rw [relative_upward_yes x d n hn raw q _ _
    ((mem_indexSet x d n hn raw l _).mpr ⟨j,rfl⟩),slotSign_erase,
    complex_slotSign_readback]
  apply congrArg (fun z => (((-1 : ℤ)^j.val : ℂ)) • z)
  exact relPull_source_eq x d n hn raw q a _ _ _ _ _
    (deletion_readback x d n hn raw l j).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029OrderedForms
