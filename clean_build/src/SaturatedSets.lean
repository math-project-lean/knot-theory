import NativePacketOriginalTargetStage
import CutRows
import Mathlib.Topology.Compactness.LocallyCompact

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 8000

open Set Topology

namespace Knot036.Chart

open KnotHolonomy.ContractRevision20261117.SourceForward0306

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  (A : NativeAtlasData X) (L : NativeAtlasLaws A)


include L in
theorem saturated_enlarge (i : A.Chart) (K : Set A.Model) (hc : IsCompact K) (hs : K ⊆ A.domain i) :
    ∃ U, K ⊆ U ∧ IsCompact U ∧ U ⊆ A.domain i ∧
      (∀ g, A.deck i g '' U = U) ∧ A.projection i '' U = A.projection i '' K := by
  letI : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩
  let U : Set A.Model := ⋃ g : ZMod (A.order i), A.deck i g '' K
  have hKeep : K ⊆ U := by
    intro z hz
    exact mem_iUnion.mpr ⟨0, z, hz, A.deck_zero i z (hs hz)⟩
  have hCompact : IsCompact U := isCompact_iUnion fun g =>
    hc.image_of_continuousOn ((A.deck_smooth i g).continuousOn.mono hs)
  have hDomain : U ⊆ A.domain i := by
    intro z hz
    obtain ⟨g, y, hy, rfl⟩ := mem_iUnion.mp hz
    exact A.deck_mem i g y (hs hy)
  have hStable (g : ZMod (A.order i)) : A.deck i g '' U ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h, y, hy, rfl⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨g + h, y, hy, A.deck_add i g h y (hs hy)⟩
  refine ⟨U, hKeep, hCompact, hDomain, ?_, ?_⟩
  · intro g
    apply Set.Subset.antisymm (hStable g)
    intro z hz
    refine ⟨A.deck i (-g) z, hStable (-g) ⟨z, hz, rfl⟩, ?_⟩
    rw [← A.deck_add i g (-g) z (hDomain hz), add_neg_cancel, A.deck_zero i z (hDomain hz)]
  · apply Set.Subset.antisymm _ (image_mono hKeep)
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨g, y, hy, rfl⟩ := mem_iUnion.mp hz
    exact ⟨y, hy, (A.deck_projection i g y (hs hy)).symm⟩


variable [CompactSpace X]

include L in
theorem guarded_patch (a : Label A) :
    ∃ U, tsupport (factor A a) ⊆ interior U ∧ IsCompact U ∧ U ⊆ A.domain (patch A a) ∧
      ∀ g, A.deck (patch A a) g '' U = U := by
  obtain ⟨K, hc, hi, hs⟩ := exists_compact_between (factor_compact A a)
    (A.domain_open (patch A a)) (factor_support A a)
  obtain ⟨U, hKU, hU, hDomain, hDeck, _⟩ := saturated_enlarge A L (patch A a) K hc hs
  exact ⟨U, hi.trans (interior_mono hKU), hU, hDomain, hDeck⟩

#print axioms saturated_enlarge
#print axioms guarded_patch


end Knot036.Chart
end
