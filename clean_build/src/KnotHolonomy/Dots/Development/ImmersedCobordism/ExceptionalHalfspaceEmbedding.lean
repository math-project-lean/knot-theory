import KnotHolonomy.Dots.Development.ImmersedCobordism.ExceptionalHalfspaceCharts

/-! # Genuine exceptional and perturbed sphere embeddings in the fixed half-space local model -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem exceptionalPoint_halfspace_isImmersionAt (b : Bool) (p : BlowupSphere)
    (hp : p ∈ (exceptionalBaseChart b).source) :
    IsImmersionAtOfComplement ℂ 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ exceptionalPoint p := by
  let c := exceptionalSourceNormalChart b p
  let e := exceptionalHalfspaceNormalChart b p
  have hc : p ∈ c.source := exceptionalSourceNormalChart_mem_source b p hp
  apply IsImmersionAtOfComplement.mk_of_continuousAt exceptionalPoint_continuous.continuousAt complexFour c e
    hc (exceptionalPoint_mem_halfspace_chart b p p hc)
    (exceptionalSourceNormalChart_mem_maximalAtlas b p) (exceptionalHalfspaceNormalChart_mem_maximalAtlas b p)
  intro u hu
  rw [OpenPartialHomeomorph.extend_target] at hu
  have hut : u ∈ c.target := hu.1
  have hq : c.symm u ∈ c.source := c.map_target hut
  change (𝓡∂ 4) (exceptionalHalfspaceNormalChart b p (exceptionalPoint (c.symm u))) = complexFour (u, 0)
  rw [exceptionalHalfspaceNormalChart_zero_section b p (c.symm u) hq, c.right_inv hut]

theorem exceptionalPoint_halfspace_isImmersionOfComplement :
    IsImmersionOfComplement ℂ 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ exceptionalPoint := by
  intro p
  rcases blowupSphereCharts_cover p with hn | hs
  · exact exceptionalPoint_halfspace_isImmersionAt false p hn
  · exact exceptionalPoint_halfspace_isImmersionAt true p hs

theorem exceptionalPoint_halfspace_isSmoothEmbedding :
    IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ exceptionalPoint :=
  ⟨exceptionalPoint_halfspace_isImmersionOfComplement.isImmersion, exceptionalPoint_isClosedEmbedding.isEmbedding⟩

/-- The actual fiber translation in the fixed half-space model has the same literal inverse. -/
def exceptionalTranslationHalfspaceDiffeomorph (ε : ℝ) :
    Diffeomorph (𝓡∂ 4) (𝓡∂ 4) LocalBlowup LocalBlowup ∞ :=
  (localBlowupModelChange.symm.trans (exceptionalTranslationDiffeomorph ε)).trans localBlowupModelChange

@[simp] theorem exceptionalTranslationHalfspaceDiffeomorph_value (ε : ℝ) (x : LocalBlowup) :
    exceptionalTranslationHalfspaceDiffeomorph ε x = exceptionalTranslation ε x := rfl

theorem exceptionalPerturbation_halfspace_isImmersionOfComplement (ε : ℝ) :
    IsImmersionOfComplement ℂ 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ (exceptionalPerturbation ε) := by
  have h := exceptionalPoint_halfspace_isImmersionOfComplement.comp_diffeomorph
    (exceptionalTranslationHalfspaceDiffeomorph ε)
  apply h.congr
  funext s
  exact exceptionalTranslation_zero_section ε s

theorem exceptionalPerturbation_halfspace_isSmoothEmbedding (ε : ℝ) :
    IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ (exceptionalPerturbation ε) :=
  ⟨(exceptionalPerturbation_halfspace_isImmersionOfComplement ε).isImmersion,
    (exceptionalPerturbation_isClosedEmbedding ε).isEmbedding⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism
