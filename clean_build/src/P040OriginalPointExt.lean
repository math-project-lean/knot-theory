import P040DG03OriginalTube

/-! Point restrictions detect the original absolute class. The finite
separating hull is the existing PD05/PD06 one at K = O = univ. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
open Set Function CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06
open DG01 DG01.RationalCap DG07 PD05 PD06

theorem supportPointInjective_of_compact_separating
    {X : Type} [TopologicalSpace X] (k : ℕ) (F : Set X) (hF : IsCompact F)
    (h : SeparatingNeighborhoods k F) : allPointRestrictionInjective k F := by
  obtain ⟨L,_,hL,hFL,_,hi⟩ := h F hF Subset.rfl univ isOpen_univ (subset_univ _)
  have he : L = F := subset_antisymm (hL.trans inter_subset_left) hFL
  exact he ▸ hi

theorem absolute_ext_of_separating
    {X : Type} [TopologicalSpace X] [CompactSpace X] (k : ℕ)
    (h : SeparatingNeighborhoods k (univ : Set X))
    (a b : AbsoluteH X k)
    (same : ∀ p : X, (absoluteRestriction X k {p}).hom a =
      (absoluteRestriction X k {p}).hom b) : a = b := by
  apply (absoluteToUnivSupport X k).toLinearEquiv.injective
  apply supportPointInjective_of_compact_separating k (univ : Set X) isCompact_univ h
  intro p
  exact same p.val

open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

theorem originalDouble_allPointRestrictionInjective4
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) :
    allPointRestrictionInjective 4 (univ : Set (doubleTop x d n hn)) := by
  letI := GC01.actualAuxiliaryDouble_compact x d n hn
  exact supportPointInjective_of_compact_separating 4 _ isCompact_univ
    (GC02.actualDouble_capAndWholeSeparating x d n hn).2

theorem originalDouble_homology4_ext
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (a b : AbsoluteH (doubleTop x d n hn) 4)
    (same : ∀ p : doubleTop x d n hn,
      (absoluteRestriction (doubleTop x d n hn) 4 {p}).hom a =
      (absoluteRestriction (doubleTop x d n hn) 4 {p}).hom b) : a = b := by
  letI := GC01.actualAuxiliaryDouble_compact x d n hn
  exact absolute_ext_of_separating 4
    (GC02.actualDouble_capAndWholeSeparating x d n hn).2 a b same

#print axioms originalDouble_allPointRestrictionInjective4
#print axioms originalDouble_homology4_ext
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06
