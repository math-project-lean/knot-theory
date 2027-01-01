import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07SmoothHomotopyOperator
noncomputable section
set_option autoImplicit false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
variable {F : Type*} [TopologicalSpace F]

/-- The closed support bound for all times at once. Its complement is an
open germ on which the entire interval of pullbacks and contractions vanishes. -/
def trackSet (P : F × ℝ → F) (A : Set F) : Set F :=
  Prod.fst '' ((univ ×ˢ Icc (0:ℝ) 1) ∩ P ⁻¹' A)

theorem mem_trackSet {P : F × ℝ → F} {A : Set F} {p : F} :
    p ∈ trackSet P A ↔ ∃ s ∈ Icc (0:ℝ) 1, P (p,s) ∈ A := by
  constructor
  · rintro ⟨⟨q,s⟩,⟨⟨_,hs⟩,hA⟩,rfl⟩
    exact ⟨s,hs,hA⟩
  · rintro ⟨s,hs,hA⟩
    exact ⟨(p,s),⟨⟨mem_univ _,hs⟩,hA⟩,rfl⟩

theorem trackSet_compact [CompactSpace F] {P : F × ℝ → F} (hP : Continuous P)
    {A : Set F} (hA : IsClosed A) : IsCompact (trackSet P A) :=
  ((isCompact_univ.prod isCompact_Icc).inter_right (hA.preimage hP)).image continuous_fst

theorem trackSet_disjoint {P : F × ℝ → F} {A B : Set F} (hAB : Disjoint A B)
    (hP : ∀ p ∈ B, ∀ s ∈ Icc (0:ℝ) 1, P (p,s) ∈ B) :
    Disjoint (trackSet P A) B := by
  refine Set.disjoint_left.mpr ?_
  intro p hp hB
  obtain ⟨s,hs,ha⟩ := mem_trackSet.mp hp
  exact Set.disjoint_left.mp hAB ha (hP p hB s hs)

/-- Continuous boundary-fixing homotopies give a single compact interior
bound for every prism value of an interior-compact input. -/
theorem trackSet_inside [CompactSpace F] [T2Space F] {P : F × ℝ → F} (hP : Continuous P)
    {A M : Set F} (hA : IsCompact A) (hAM : A ⊆ M)
    (hPfix : ∀ p ∉ M, ∀ s ∈ Icc (0:ℝ) 1, P (p,s) = p) :
    IsCompact (trackSet P A) ∧ trackSet P A ⊆ M := by
  refine ⟨trackSet_compact hP hA.isClosed, ?_⟩
  intro p hp
  by_contra hm
  obtain ⟨s,hs,ha⟩ := mem_trackSet.mp hp
  rw [hPfix p hm s hs] at ha
  exact hm (hAM ha)

#print axioms trackSet_compact
#print axioms trackSet_inside
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
