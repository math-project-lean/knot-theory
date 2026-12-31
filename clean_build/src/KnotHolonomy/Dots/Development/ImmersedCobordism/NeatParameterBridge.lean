import KnotHolonomy.Dots.Development.ImmersedCobordism.NeatChartBridge

/-! # Restricting actual radial inverse charts to actual half-space domains -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry HalfspaceAtlas

/-- A smooth local parameterization whose actual image has the proved half-space
cut gives the actual inverse cut chart. -/
def HalfspaceAtlas.AmbientHalfspaceChart.ofParameterization
    {n : ℕ} [NeZero n] {S : Set (EN n)}
    (e : OpenPartialHomeomorph (EN n) (EN n))
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hcut : ∀ u ∈ e.source, e u ∈ S ↔ 0 ≤ u 0) : AmbientHalfspaceChart S where
  ambient := e.symm
  smooth := hi
  smooth_symm := he
  cut y hy := by simpa only [e.right_inv hy] using hcut (e.symm y) (e.map_target hy)

/-- A pair of actual half-space parameterizations, with the literal map equal to
the plane restriction of the ambient one, proves a strong local immersion.
The source chart is genuinely restricted so its entire surface image lies in
the ambient chart. -/
theorem isImmersionAt_of_halfspace_parameterizations
    {S : Set E2} {T : Set E4}
    (C : S → AmbientHalfspaceChart S)
    (hC : ∀ x : S, (x : E2) ∈ (C x).ambient.source)
    (D : T → AmbientHalfspaceChart T)
    (hD : ∀ y : T, (y : E4) ∈ (D y).ambient.source)
    (f : S → T) (x : S) (hf : ContinuousAt f x)
    (e₂ : OpenPartialHomeomorph E2 E2) (e₄ : OpenPartialHomeomorph E4 E4)
    (h₂ : ContDiffOn ℝ ∞ e₂ e₂.source) (hi₂ : ContDiffOn ℝ ∞ e₂.symm e₂.target)
    (h₄ : ContDiffOn ℝ ∞ e₄ e₄.source) (hi₄ : ContDiffOn ℝ ∞ e₄.symm e₄.target)
    (hcut₂ : ∀ u ∈ e₂.source, e₂ u ∈ S ↔ 0 ≤ u 0)
    (hcut₄ : ∀ v ∈ e₄.source, e₄ v ∈ T ↔ 0 ≤ v 0)
    (hx : (x : E2) ∈ e₂.target)
    (hpx : sourcePlane (e₂.symm x) ∈ e₄.source)
    (hplane : ∀ q : S, (q : E2) ∈ e₂.target →
      e₄ (sourcePlane (e₂.symm q)) = (f q : E4)) :
    letI := chartedSpace C hC
    letI := chartedSpace D hD
    IsImmersionAtOfComplement E2 (𝓡∂ 2) (𝓡∂ 4) ∞ f x := by
  let U : Set E2 := sourcePlane ⁻¹' e₄.source
  have hU : IsOpen U := e₄.open_source.preimage sourcePlane.continuous
  let a := e₂.restrOpen U hU
  have ha : ContDiffOn ℝ ∞ a a.source := h₂.mono inter_subset_left
  have hai : ContDiffOn ℝ ∞ a.symm a.target := hi₂.mono inter_subset_left
  have hacut : ∀ u ∈ a.source, a u ∈ S ↔ 0 ≤ u 0 :=
    fun u hu => hcut₂ u hu.1
  let c := AmbientHalfspaceChart.ofParameterization a ha hai hacut
  let d := AmbientHalfspaceChart.ofParameterization e₄ h₄ hi₄ hcut₄
  have hcx : (x : E2) ∈ c.ambient.source := ⟨hx, hpx⟩
  have hmaps : ∀ q : S, (q : E2) ∈ c.ambient.source → (f q : E4) ∈ d.ambient.source := by
    intro q hq
    have hq' : (q : E2) ∈ e₂.target ∧ sourcePlane (e₂.symm q) ∈ e₄.source := hq
    rw [← hplane q hq'.1]
    exact e₄.map_source hq'.2
  apply isImmersionAt_of_halfspace_charts C hC D hD f x hf c d hcx (hmaps x hcx) hmaps
  intro q hq
  have hq' : (q : E2) ∈ e₂.target ∧ sourcePlane (e₂.symm q) ∈ e₄.source := hq
  change e₄.symm (f q : E4) = sourcePlane (e₂.symm q)
  rw [← hplane q hq'.1, e₄.left_inv hq'.2]

end KnotHolonomy.Dots.Development.ImmersedCobordism
