import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ReflectedSeries
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped BigOperators ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

def positiveHalf4 : Set (EuclideanSpace ℝ (Fin 4)) := {z | 0 ≤ z.ofLp 0}
def negativeHalf4 : Set (EuclideanSpace ℝ (Fin 4)) := {z | z.ofLp 0 ≤ 0}

def reflectionDomain4 (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin 4))) :
    Set (EuclideanSpace ℝ (Fin 4)) :=
  U ∩ ⋂ j : Fin (N+1), (normalRescale4 (reflectionNode N j)) ⁻¹' U

theorem reflectionDomain4_open (N : ℕ) {U : Set (EuclideanSpace ℝ (Fin 4))}
    (hU : IsOpen U) : IsOpen (reflectionDomain4 N U) :=
  hU.inter (isOpen_iInter_of_finite (fun j => hU.preimage
    (normalRescale4 (reflectionNode N j)).continuous))

theorem reflectionDomain4_boundary (N : ℕ) {U : Set (EuclideanSpace ℝ (Fin 4))}
    {q : EuclideanSpace ℝ (Fin 4)} (hq : q ∈ U) (hzero : q.ofLp 0 = 0) :
    q ∈ reflectionDomain4 N U := by
  refine ⟨hq,Set.mem_iInter.mpr ?_⟩
  intro j
  change normalRescale4 (reflectionNode N j) q ∈ U
  rw [normalRescale4_boundary_fixed _ q hzero]
  exact hq

def finiteReflectionExtension4 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (N : ℕ) (f : EuclideanSpace ℝ (Fin 4) → F) (z : EuclideanSpace ℝ (Fin 4)) : F :=
  if 0 ≤ z.ofLp 0 then f z else reflectedFunction4 N f z

def finiteReflectionJets4 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (N : ℕ) (P : EuclideanSpace ℝ (Fin 4) → FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin 4)) F)
    (z : EuclideanSpace ℝ (Fin 4)) (k : ℕ) :=
  if 0 ≤ z.ofLp 0 then P z k else reflectedSeries4 N P z k

/-- A genuine finite-order extension, explicitly built from the input Taylor
series on the positive halfspace. No extension or collar is assumed. -/
theorem finiteReflectionExtension4_hasTaylor
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (N : ℕ) {U : Set (EuclideanSpace ℝ (Fin 4))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin 4) → F}
    {P : EuclideanSpace ℝ (Fin 4) → FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin 4)) F}
    (hf : HasFTaylorSeriesUpToOn (N : WithTop ℕ∞) f P (U ∩ positiveHalf4)) :
    HasFTaylorSeriesUpToOn (N : WithTop ℕ∞)
      (finiteReflectionExtension4 N f) (finiteReflectionJets4 N P) (reflectionDomain4 N U) := by
  have hpos : IsClosed positiveHalf4 :=
    isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 4)).continuous
  have hneg : IsClosed negativeHalf4 :=
    isClosed_le (EuclideanSpace.proj (0 : Fin 4)).continuous continuous_const
  have hcover : positiveHalf4 ∪ negativeHalf4 = Set.univ := by
    ext z
    exact ⟨fun _ => mem_univ _,fun _ => le_total 0 (z.ofLp 0)⟩
  have hp := hf.mono (show reflectionDomain4 N U ∩ positiveHalf4 ⊆ U ∩ positiveHalf4 from
    fun z hz => ⟨hz.1.1,hz.2⟩)
  have hn := reflectedSeries4_hasTaylor N hf
    (T := reflectionDomain4 N U ∩ negativeHalf4) (by
      intro j z hz
      exact ⟨Set.mem_iInter.mp hz.1.2 j,
        reflectionNode_rescale_maps_halfspace N j z hz.2⟩)
  apply taylorSeries_local_closed_cover (reflectionDomain4_open N hU) hpos hneg hcover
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

#print axioms reflectionDomain4_boundary
#print axioms finiteReflectionExtension4_hasTaylor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
