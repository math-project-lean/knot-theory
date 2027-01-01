import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CompactCutoff
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Actual finite-order globally supported extension agreeing on an entire
specified compact set, rather than merely an N-dependent point neighborhood. -/
theorem compactFinite_supported_extension
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [HasContDiffBump E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {n : ℕ∞} {g : E → F} (hg : ContDiffOn ℝ (n : WithTop ℕ∞) g U) :
    ∃ v : E → F, ContDiff ℝ (n : WithTop ℕ∞) v ∧ HasCompactSupport v ∧ Set.EqOn v g K := by
  obtain ⟨b,hb,hbc,hbu,hb1⟩ := compactSmoothCutoff hK hU hKU
  let v : E → F := fun z => b z • g z
  have hv : ContDiff ℝ (n : WithTop ℕ∞) v := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact (hb.of_le (show (n : WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt.smul
        ((hg z hz).contDiffAt (hU.mem_nhds hz))
    · have hout : z ∉ tsupport b := fun h => hz (hbu h)
      have hb0 : ∀ᶠ y in nhds z, b y = 0 := by
        filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds hout] with y hy
        by_contra h
        exact hy (subset_closure h)
      apply (contDiff_const : ContDiff ℝ (n : WithTop ℕ∞) (fun _ : E => (0 : F))).contDiffAt.congr_of_eventuallyEq
      filter_upwards [hb0] with y hy
      change b y • g y = 0
      rw [hy,zero_smul]
  refine ⟨v,hv,hbc.smul_right,?_⟩
  intro z hz
  change b z • g z = g z
  rw [hb1 z hz,one_smul]

#print axioms compactFinite_supported_extension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
