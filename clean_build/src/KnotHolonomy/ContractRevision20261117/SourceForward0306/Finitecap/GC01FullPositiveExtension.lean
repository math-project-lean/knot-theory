import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ReflectionExtension
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped BigOperators ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Finite-order extension domain keeps the ENTIRE original positive region.
Only its negative-side thickness depends on the reflection order. -/
def fullPositiveReflectionDomain4 (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin 4))) :=
  (U ∩ {z | 0 < z.ofLp 0}) ∪ reflectionDomain4 N U

theorem fullPositiveReflectionDomain4_open (N : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin 4))} (hU : IsOpen U) :
    IsOpen (fullPositiveReflectionDomain4 N U) :=
  (hU.inter (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 4)).continuous)).union
    (reflectionDomain4_open N hU)

theorem fullPositiveReflectionDomain4_subset (N : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin 4))) :
    fullPositiveReflectionDomain4 N U ⊆ U := by
  intro z hz
  rcases hz with hz | hz
  · exact hz.1
  · exact hz.1

theorem fullPositiveReflectionDomain4_contains (N : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin 4))) :
    U ∩ positiveHalf4 ⊆ fullPositiveReflectionDomain4 N U := by
  intro z hz
  by_cases h : z.ofLp 0 = 0
  · exact Or.inr (reflectionDomain4_boundary N hz.1 h)
  · exact Or.inl ⟨hz.1,lt_of_le_of_ne hz.2 (Ne.symm h)⟩

theorem fullPositiveReflectionDomain4_nonpositive (N : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin 4))) {z : EuclideanSpace ℝ (Fin 4)}
    (hz : z ∈ fullPositiveReflectionDomain4 N U) (hn : z ∈ negativeHalf4) :
    z ∈ reflectionDomain4 N U := by
  rcases hz with hz | hz
  · have hp : 0 < z.ofLp 0 := hz.2
    have hm : z.ofLp 0 ≤ 0 := hn
    exact (not_lt_of_ge hm hp).elim
  · exact hz

theorem finiteReflectionExtension4_fullPositive_hasTaylor
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (N : ℕ) {U : Set (EuclideanSpace ℝ (Fin 4))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin 4) → F}
    {P : EuclideanSpace ℝ (Fin 4) → FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin 4)) F}
    (hf : HasFTaylorSeriesUpToOn (N : WithTop ℕ∞) f P (U ∩ positiveHalf4)) :
    HasFTaylorSeriesUpToOn (N : WithTop ℕ∞)
      (finiteReflectionExtension4 N f) (finiteReflectionJets4 N P) (fullPositiveReflectionDomain4 N U) := by
  have hpos : IsClosed positiveHalf4 :=
    isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 4)).continuous
  have hneg : IsClosed negativeHalf4 :=
    isClosed_le (EuclideanSpace.proj (0 : Fin 4)).continuous continuous_const
  have hcover : positiveHalf4 ∪ negativeHalf4 = Set.univ := by
    ext z
    exact ⟨fun _ => mem_univ _,fun _ => le_total 0 (z.ofLp 0)⟩
  have hp := hf.mono (show fullPositiveReflectionDomain4 N U ∩ positiveHalf4 ⊆ U ∩ positiveHalf4 from
    fun z hz => ⟨fullPositiveReflectionDomain4_subset N U hz.1,hz.2⟩)
  have hn := reflectedSeries4_hasTaylor N hf
    (T := fullPositiveReflectionDomain4 N U ∩ negativeHalf4) (by
      intro j z hz
      exact ⟨Set.mem_iInter.mp (fullPositiveReflectionDomain4_nonpositive N U hz.1 hz.2).2 j,
        reflectionNode_rescale_maps_halfspace N j z hz.2⟩)
  apply taylorSeries_local_closed_cover (fullPositiveReflectionDomain4_open N hU) hpos hneg hcover
  · apply finiteTaylorSeries_congr_jets N hp
    · intro z hz
      exact if_pos (show 0 ≤ z.ofLp 0 from hz.2)
    · intro k hk z hz
      exact if_pos (show 0 ≤ z.ofLp 0 from hz.2)
  · apply finiteTaylorSeries_congr_jets N hn
    · intro z hz
      by_cases h : 0 ≤ z.ofLp 0
      · have hzero : z.ofLp 0 = 0 := le_antisymm hz.2 h
        simp only [finiteReflectionExtension4,if_pos h]
        exact (reflectedFunction4_boundary N f z hzero).symm
      · simp only [finiteReflectionExtension4,if_neg h]
    · intro k hk z hz
      by_cases h : 0 ≤ z.ofLp 0
      · have hzero : z.ofLp 0 = 0 := le_antisymm hz.2 h
        simp only [finiteReflectionJets4,if_pos h]
        exact (reflectedSeries4_boundary N k hk P z hzero).symm
      · simp only [finiteReflectionJets4,if_neg h]

#print axioms fullPositiveReflectionDomain4_contains
#print axioms finiteReflectionExtension4_fullPositive_hasTaylor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
