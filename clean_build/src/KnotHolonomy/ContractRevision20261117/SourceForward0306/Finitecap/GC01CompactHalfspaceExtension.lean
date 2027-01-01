import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CompactFiniteExtension
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01FullPositiveExtension
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- A fixed compact positive subset is preserved by every actual finite-order
extension. No common negative thickness is needed or claimed. -/
theorem halfspace_compact_finite_extension
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K U : Set (EuclideanSpace ℝ (Fin 4))} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U ∩ positiveHalf4)
    {f : EuclideanSpace ℝ (Fin 4) → F}
    (hf : ContDiffOn ℝ ∞ f (U ∩ positiveHalf4)) (N : ℕ) :
    ∃ v : EuclideanSpace ℝ (Fin 4) → F,
      ContDiff ℝ (N : WithTop ℕ∞) v ∧ HasCompactSupport v ∧ Set.EqOn v f K := by
  let I := modelWithCornersEuclideanHalfSpace 4
  have hr : range I = positiveHalf4 := by
    ext z
    constructor
    · rintro ⟨q,hq⟩
      exact hq ▸ q.property
    · intro hz
      exact ⟨⟨z,hz⟩,rfl⟩
  have hu : UniqueDiffOn ℝ (U ∩ positiveHalf4) := by
    rw [←hr]
    rw [Set.inter_comm]
    exact I.uniqueDiffOn.inter hU
  have ht := (hf.of_le (show (N : WithTop ℕ∞) ≤ ∞ by simp)).ftaylorSeriesWithin hu
  have hfull := finiteReflectionExtension4_fullPositive_hasTaylor N hU ht
  obtain ⟨v,hv,hc,heq⟩ := compactFinite_supported_extension hK
    (fullPositiveReflectionDomain4_open N hU)
    (hKU.trans (fullPositiveReflectionDomain4_contains N U)) hfull.contDiffOn
  refine ⟨v,hv,hc,?_⟩
  intro z hz
  rw [heq hz]
  exact if_pos (hKU hz).2

#print axioms halfspace_compact_finite_extension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
