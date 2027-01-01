import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09RationalUCT

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
open PD07Reentry1056

/-- Vanishing on a cofinal collection of the original support stages gives
vanishing of their actual compact-support direct limit.  Representatives
and equality are supplied by the accepted `PD07Data.actual`. -/
theorem cofinal_stage_subsingleton (Y : TopCat.{0}) (M : ModuleCat.{0} ℚ)
    (q : ℕ)
    (h : ∀ K : CompactSupportIndex Y, ∃ L : CompactSupportIndex Y,
      K ≤ L ∧ Subsingleton (SupportStage Y M q L)) :
    Subsingleton (compactSupportCohomology Y M q) := by
  have zero : ∀ z : compactSupportCohomology Y M q, z = 0 := by
    intro z
    obtain ⟨K, x, rfl⟩ := PD07Data.actual.representative Y M q z
    obtain ⟨L, hKL, hL⟩ := h K
    letI : Subsingleton (SupportStage Y M q L) := hL
    have equality : compactSupportOf Y M q K x = compactSupportOf Y M q L 0 := by
      apply (PD07Data.actual.equality_witness Y M q K L x 0).mpr
      exact ⟨L, hKL, le_rfl, Subsingleton.elim _ _⟩
    exact equality.trans (map_zero _)
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

/-- Cofinal vanishing of the literal relative rational homology transfers
to the literal rational compact-support cohomology through the canonical
UCT comparison, without changing either carrier. -/
theorem cofinal_homology_subsingleton (Y : TopCat.{0}) (q : ℕ)
    (h : ∀ K : CompactSupportIndex Y, ∃ L : CompactSupportIndex Y,
      K ≤ L ∧ Subsingleton (PD04.HQ q (L : Set Y))) :
    Subsingleton (compactSupportCohomology Y DG01.coeff q) := by
  apply cofinal_stage_subsingleton Y DG01.coeff q
  intro K
  obtain ⟨L, hKL, hL⟩ := h K
  letI : Subsingleton (PD04.HQ q (L : Set Y)) := hL
  exact ⟨L, hKL, actualSupportStage_subsingleton Y q L⟩

#print axioms cofinal_stage_subsingleton
#print axioms cofinal_homology_subsingleton

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
