import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.IF03
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Smooth zero gluing solely inside the original closed model. No
smoothness, or derivative, is claimed across the boundary of that model. -/
theorem withinModel_cut_extend {S U K : Set X} (hU : ∀ x ∈ U, U ∈ 𝓝[S] x)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (a : X → V) (ha : ContDiffOn ℝ ∞ a U) (hz : ∀ x ∈ U, x ∉ K → a x = 0) :
    ContDiffOn ℝ ∞ (U.indicator a) S ∧ HasCompactSupport (U.indicator a) := by
  have hzero {x : X} (hx : x ∉ K) : U.indicator a x = 0 := by
    by_cases h : x ∈ U
    · rw [indicator_of_mem h, hz x h hx]
    · exact indicator_of_notMem h a
  constructor
  · intro x hx
    by_cases hu : x ∈ U
    · have he : U.indicator a =ᶠ[𝓝[S] x] a := by
        filter_upwards [hU x hu] with y hy using indicator_of_mem hy a
      exact ((ha x hu).mono_of_mem_nhdsWithin (hU x hu)).congr_of_eventuallyEq
        he (indicator_of_mem hu a)
    · have hnot : x ∉ K := fun h => hu (hKU h)
      have hn : Kᶜ ∈ 𝓝[S] x :=
        mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hnot)
      have he : U.indicator a =ᶠ[𝓝[S] x] (fun _ => 0) := by
        filter_upwards [hn] with y hy using hzero hy
      exact contDiffWithinAt_const.congr_of_eventuallyEq he (hzero hnot)
  · apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    exact hx (hzero hn)

#print axioms withinModel_cut_extend
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
