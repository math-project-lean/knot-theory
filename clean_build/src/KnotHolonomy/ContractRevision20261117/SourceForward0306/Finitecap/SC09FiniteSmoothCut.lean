import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC02
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
open Set Function Manifold Topology
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09

variable {X H E A : Type*} [TopologicalSpace X] [TopologicalSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace H X]
variable (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X]

/-- Finite smooth cut with arbitrary native cover labels. Taking labels
for boundary-centered charts and for interior-only chart pieces permits
a common partition on the filled cap and its actual boundary. -/
structure FiniteSmoothCut (K : Set X) (U : A → Set X) (ι : Type*) where
  label : ι → A
  weight : ι → X → ℝ
  smooth (i : ι) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (weight i)
  sumsToOne (p : X) (hp : p ∈ K) : ∑ᶠ i, weight i p = 1
  subordinate (i : ι) : tsupport (weight i) ⊆ U (label i)

theorem exists_finiteSmoothCut [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    (K : Set X) (hK : IsCompact K) (U : A → Set X)
    (hU : ∀ a, IsOpen (U a)) (hCov : K ⊆ ⋃ a, U a) :
    ∃ s : Finset A, Nonempty (FiniteSmoothCut I K U s) := by
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U hU hCov
  have hc : K ⊆ ⋃ a : s, U a.val := by
    intro p hp
    obtain ⟨a,ha⟩ := mem_iUnion.mp (hs hp)
    obtain ⟨hs,hp⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨⟨a,hs⟩,hp⟩
  obtain ⟨w,hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hK.isClosed
    (fun a : s => U a.val) (fun a => hU a.val) hc
  exact ⟨s,⟨⟨Subtype.val,fun a => w a,fun a => (w a).contMDiff,
    fun p hp => w.sum_eq_one hp,hw⟩⟩⟩

#print axioms exists_finiteSmoothCut
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
