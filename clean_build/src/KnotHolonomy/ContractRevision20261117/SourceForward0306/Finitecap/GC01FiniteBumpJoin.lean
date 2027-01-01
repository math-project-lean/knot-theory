import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01FiniteCutoff
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Finite smooth cutoff union is built by b+c-b*c. No normalization denominator
or partition-of-unity existence is assumed. -/
theorem finiteSmoothBumpJoin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (U : Set E)
    (V : ι → Set E) (b : ι → E → ℝ)
    (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i))
    (hc : ∀ i ∈ s, HasCompactSupport (b i))
    (hz : ∀ i ∈ s, ∀ z ∉ U, b i z = 0)
    (h1 : ∀ i ∈ s, ∀ z ∈ V i, b i z = 1) :
    ∃ B : E → ℝ, ContDiff ℝ ∞ B ∧ HasCompactSupport B ∧
      (∀ z ∉ U, B z = 0) ∧ (∀ i ∈ s, ∀ z ∈ V i, B z = 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨fun _ => 0,contDiff_const,?_,?_,?_⟩
      · exact HasCompactSupport.intro isCompact_empty (fun _ _ => rfl)
      · intro z hz; rfl
      · simp
  | @insert i s hi ih =>
      obtain ⟨B,hB,hBc,hBz,hB1⟩ := ih
        (fun j hj => hb j (Finset.mem_insert_of_mem hj))
        (fun j hj => hc j (Finset.mem_insert_of_mem hj))
        (fun j hj => hz j (Finset.mem_insert_of_mem hj))
        (fun j hj => h1 j (Finset.mem_insert_of_mem hj))
      have hii : i ∈ insert i s := Finset.mem_insert_self i s
      refine ⟨fun z => b i z + B z - b i z * B z,
        ((hb i hii).add hB).sub ((hb i hii).mul hB),
        ((hc i hii).add hBc).sub ((hc i hii).smul_right (f' := B)),?_,?_⟩
      · intro z hzu
        change b i z + B z - b i z * B z = 0
        rw [hz i hii z hzu,hBz z hzu]
        ring
      · intro j hj z hzj
        change b i z + B z - b i z * B z = 1
        rcases Finset.mem_insert.mp hj with hji | hj
        · subst j
          rw [h1 i hii z hzj]
          ring
        · rw [hB1 j hj z hzj]
          ring

#print axioms finiteSmoothBumpJoin
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
