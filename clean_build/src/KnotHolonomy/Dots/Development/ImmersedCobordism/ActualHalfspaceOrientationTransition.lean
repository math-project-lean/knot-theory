import KnotHolonomy.Dots.Development.ImmersedCobordism.CanonicalAttachmentOrientation

/-! # Actual half-space transition derivatives and ambient orientation, including boundary points

The differential is a within-derivative on the model half-space. No two-sided
boundary derivative of the clamp map is substituted for it.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry HalfspaceAtlas

variable {S : Set E4}

def actualHalfspaceTransition (c d : AmbientHalfspaceChart S) (x₀ x₁ : S) (v : E4) : E4 :=
  (𝓡∂ 4) ((d.chart x₁) ((c.chart x₀).symm ((𝓡∂ 4).symm v)))

def actualHalfspaceTransitionDomain (c d : AmbientHalfspaceChart S) (x₀ x₁ : S) : Set E4 :=
  (𝓡∂ 4).symm ⁻¹' ((c.chart x₀).symm.trans (d.chart x₁)).source ∩ range (𝓡∂ 4)

theorem actualHalfspaceTransition_ambient_domains (c d : AmbientHalfspaceChart S) (x₀ x₁ : S)
    {v : E4} (hv : v ∈ actualHalfspaceTransitionDomain c d x₀ x₁) :
    v ∈ c.ambient.target ∧ c.ambient.symm v ∈ d.ambient.source := by
  have hcval : ((c.chart x₀).symm ((𝓡∂ 4).symm v) : E4) = c.ambient.symm ((𝓡∂ 4).symm v).val :=
    halfspaceChart_symm_val x₀ c.ambient c.cut hv.1.1
  have hcoord : ((𝓡∂ 4).symm v).val = v := (𝓡∂ 4).right_inv hv.2
  have hfirst : ((𝓡∂ 4).symm v).val ∈ c.ambient.target := hv.1.1
  have hsecond : ((c.chart x₀).symm ((𝓡∂ 4).symm v) : E4) ∈ d.ambient.source := hv.1.2
  rw [hcval, hcoord] at hsecond
  rw [hcoord] at hfirst
  exact ⟨hfirst, hsecond⟩

theorem actualHalfspaceTransition_eq_ambient (c d : AmbientHalfspaceChart S) (x₀ x₁ : S)
    {v : E4} (hv : v ∈ actualHalfspaceTransitionDomain c d x₀ x₁) :
    actualHalfspaceTransition c d x₀ x₁ v = d.ambient (c.ambient.symm v) := by
  have hcval : ((c.chart x₀).symm ((𝓡∂ 4).symm v) : E4) = c.ambient.symm ((𝓡∂ 4).symm v).val :=
    halfspaceChart_symm_val x₀ c.ambient c.cut hv.1.1
  have hdval : (𝓡∂ 4) ((d.chart x₁) ((c.chart x₀).symm ((𝓡∂ 4).symm v))) =
      d.ambient ((c.chart x₀).symm ((𝓡∂ 4).symm v)) :=
    halfspaceChart_apply_val x₁ d.ambient d.cut hv.1.2
  change (𝓡∂ 4) ((d.chart x₁) ((c.chart x₀).symm ((𝓡∂ 4).symm v))) = _
  have hcoord : ((𝓡∂ 4).symm v).val = v := (𝓡∂ 4).right_inv hv.2
  rw [hdval, hcval, hcoord]

theorem actualHalfspaceTransitionDomain_mem_nhdsWithin (c d : AmbientHalfspaceChart S) (x₀ x₁ : S)
    {v : E4} (hv : v ∈ actualHalfspaceTransitionDomain c d x₀ x₁) :
    actualHalfspaceTransitionDomain c d x₀ x₁ ∈ 𝓝[range (𝓡∂ 4)] v :=
  inter_mem (mem_nhdsWithin_of_mem_nhds
    ((((c.chart x₀).symm.trans (d.chart x₁)).open_source.preimage (𝓡∂ 4).continuous_symm).mem_nhds hv.1))
    self_mem_nhdsWithin

/-- The actual within-derivative of the chart transition equals the genuine ambient transition derivative. -/
theorem actualHalfspaceTransition_fderivWithin (c d : AmbientHalfspaceChart S) (x₀ x₁ : S)
    {v : E4} (hv : v ∈ actualHalfspaceTransitionDomain c d x₀ x₁) :
    fderivWithin ℝ (actualHalfspaceTransition c d x₀ x₁) (range (𝓡∂ 4)) v =
      fderiv ℝ (d.ambient ∘ c.ambient.symm) v := by
  have heq : actualHalfspaceTransition c d x₀ x₁ =ᶠ[𝓝[range (𝓡∂ 4)] v] d.ambient ∘ c.ambient.symm := by
    filter_upwards [actualHalfspaceTransitionDomain_mem_nhdsWithin c d x₀ x₁ hv] with w hw
    exact actualHalfspaceTransition_eq_ambient c d x₀ x₁ hw
  rw [heq.fderivWithin_eq (actualHalfspaceTransition_eq_ambient c d x₀ x₁ hv)]
  have hdom := actualHalfspaceTransition_ambient_domains c d x₀ x₁ hv
  have hc := (c.smooth_symm.contDiffAt (c.ambient.open_target.mem_nhds hdom.1)).differentiableAt (by simp)
  have hd := (d.smooth.contDiffAt (d.ambient.open_source.mem_nhds hdom.2)).differentiableAt (by simp)
  exact (hd.comp v hc).fderivWithin ((𝓡∂ 4).uniqueDiffOn v hv.2)

/-- Exact orientation coefficient law for the actual transition, including original boundary points. -/
theorem actualHalfspaceTransition_orientation_density (c d : AmbientHalfspaceChart S) (x₀ x₁ : S)
    {v : E4} (hv : v ∈ actualHalfspaceTransitionDomain c d x₀ x₁) :
    orientationDensity c v = orientationDensity d (actualHalfspaceTransition c d x₀ x₁ v) *
      LinearMap.det (fderivWithin ℝ (actualHalfspaceTransition c d x₀ x₁) (range (𝓡∂ 4)) v).toLinearMap := by
  rw [actualHalfspaceTransition_fderivWithin c d x₀ x₁ hv, actualHalfspaceTransition_eq_ambient c d x₀ x₁ hv]
  have hdom := actualHalfspaceTransition_ambient_domains c d x₀ x₁ hv
  exact orientationDensity_transition c d hdom.1 hdom.2

theorem actualHalfspaceTransition_orientation_positive (c d : AmbientHalfspaceChart S) (x₀ x₁ : S)
    {v : E4} (hv : v ∈ actualHalfspaceTransitionDomain c d x₀ x₁) :
    0 < orientationDensity c v * orientationDensity d (actualHalfspaceTransition c d x₀ x₁ v) *
      LinearMap.det (fderivWithin ℝ (actualHalfspaceTransition c d x₀ x₁) (range (𝓡∂ 4)) v).toLinearMap := by
  rw [mul_assoc, ← actualHalfspaceTransition_orientation_density c d x₀ x₁ hv]
  exact mul_self_pos.mpr (orientationDensity_ne_zero c (actualHalfspaceTransition_ambient_domains c d x₀ x₁ hv).1)

end KnotHolonomy.Dots.Development.ImmersedCobordism
