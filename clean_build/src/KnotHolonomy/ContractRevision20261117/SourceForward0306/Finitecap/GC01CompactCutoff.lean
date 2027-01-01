import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01FiniteBumpJoin
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- A finite constructed cutoff equal to one on a given compact set, with
its actual support contained in the specified open neighborhood. -/
theorem compactSmoothCutoff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [HasContDiffBump E]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ B : E → ℝ, ContDiff ℝ ∞ B ∧ HasCompactSupport B ∧
      tsupport B ⊆ U ∧ ∀ z ∈ K, B z = 1 := by
  classical
  have hlocal : ∀ q : K, ∃ b : ContDiffBump q.val, tsupport (b : E → ℝ) ⊆ U := by
    intro q
    obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hU q.val (hKU q.property)
    let b : ContDiffBump q.val := ⟨r/4,r/2,by positivity,by linarith⟩
    refine ⟨b,?_⟩
    rw [b.tsupport_eq]
    intro z hz
    apply hrU
    change dist z q.val < r
    have hz' : dist z q.val ≤ r/2 := hz
    linarith
  choose b hb using hlocal
  let V : K → Set E := fun q => Metric.ball q.val (b q).rIn
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover V (fun q => Metric.isOpen_ball) (by
    intro z hz
    apply Set.mem_iUnion.mpr
    refine ⟨⟨z,hz⟩,?_⟩
    exact Metric.mem_ball_self (b ⟨z,hz⟩).rIn_pos)
  let C : Set E := ⋃ q ∈ t, tsupport (b q : E → ℝ)
  have hall : ∀ a : Finset K, IsCompact (⋃ q ∈ a, tsupport (b q : E → ℝ)) := by
    intro a
    induction a using Finset.induction_on with
    | empty => simpa using (isCompact_empty : IsCompact (∅ : Set E))
    | @insert q a hqa ih =>
        simpa using (b q).hasCompactSupport.union ih
  have hC : IsCompact C := hall t
  have hCU : C ⊆ U := by
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨q,hz⟩
    rcases Set.mem_iUnion.mp hz with ⟨hq,hz⟩
    exact hb q hz
  obtain ⟨B,hB,hBc,hB0,hB1⟩ := finiteSmoothBumpJoin t C V (fun q => (b q : E → ℝ))
    (fun q _ => (b q).contDiff) (fun q _ => (b q).hasCompactSupport)
    (by
      intro q hq z hz
      by_contra h
      exact hz (Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨hq,subset_closure h⟩⟩))
    (by
      intro q hq z hz
      apply (b q).one_of_mem_closedBall
      change dist z q.val ≤ (b q).rIn
      exact le_of_lt hz)
  refine ⟨B,hB,hBc,?_,?_⟩
  · apply Set.Subset.trans _ hCU
    apply closure_minimal _ hC.isClosed
    intro z hz
    by_contra hn
    exact hz (hB0 z hn)
  · intro z hz
    rcases Set.mem_iUnion.mp (ht hz) with ⟨q,hz⟩
    rcases Set.mem_iUnion.mp hz with ⟨hq,hz⟩
    exact hB1 q hq z hz

#print axioms compactSmoothCutoff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
