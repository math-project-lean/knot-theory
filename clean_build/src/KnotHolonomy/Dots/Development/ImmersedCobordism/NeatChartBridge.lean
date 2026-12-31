import KnotHolonomy.Dots.Development.ImmersedCobordism.BoundaryDefiningFunctions

/-!
# Strong immersion from actual compatible half-space normal-form charts

All maximal-atlas compatibility is proved from the ambient transition maps.
The normal-form theorem consumes actual chart identities, not a presumed
immersion, neatness, or cobordism certificate.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open HalfspaceAtlas
local instance {n : ℕ} [NeZero n] : Coe (EuclideanHalfSpace n) (EN n) := ⟨fun x => x.val⟩

/-- Any further genuine ambient cut chart is compatible with the constructed
atlas, even if it was not one of the selected covering charts. -/
theorem HalfspaceAtlas.AmbientHalfspaceChart.mem_maximalAtlas
    {n : ℕ} [NeZero n] {S : Set (EN n)}
    (C : S → AmbientHalfspaceChart S)
    (hC : ∀ x : S, (x : EN n) ∈ (C x).ambient.source)
    (c : AmbientHalfspaceChart S) (x₀ : S) :
    let := chartedSpace C hC
    c.chart x₀ ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ S := by
  let := chartedSpace C hC
  change ∀ e ∈ range (fun x : S => (C x).chart x),
    (c.chart x₀).symm.trans e ∈ contDiffGroupoid ∞ (𝓡∂ n) ∧
    e.symm.trans (c.chart x₀) ∈ contDiffGroupoid ∞ (𝓡∂ n)
  rintro e ⟨x, rfl⟩
  constructor
  · exact ⟨transition_contDiffOn c (C x) x₀ x,
      transition_contDiffOn (C x) c x x₀⟩
  · exact ⟨transition_contDiffOn (C x) c x x₀,
      transition_contDiffOn c (C x) x₀ x⟩

/-- Actual half-space charts whose ambient coordinates intertwine the actual
map with the standard source plane prove Mathlib's strong local immersion. -/
theorem isImmersionAt_of_halfspace_charts
    {S : Set E2} {T : Set E4}
    (C : S → AmbientHalfspaceChart S)
    (hC : ∀ x : S, (x : E2) ∈ (C x).ambient.source)
    (D : T → AmbientHalfspaceChart T)
    (hD : ∀ y : T, (y : E4) ∈ (D y).ambient.source)
    (f : S → T) (x : S) (hf : ContinuousAt f x)
    (c : AmbientHalfspaceChart S) (d : AmbientHalfspaceChart T)
    (hx : (x : E2) ∈ c.ambient.source)
    (hfx : (f x : E4) ∈ d.ambient.source)
    (hmaps : ∀ q : S, (q : E2) ∈ c.ambient.source → (f q : E4) ∈ d.ambient.source)
    (hplane : ∀ q : S, (q : E2) ∈ c.ambient.source →
      d.ambient (f q : E4) = sourcePlane (c.ambient q)) :
    let := chartedSpace C hC
    let := chartedSpace D hD
    IsImmersionAtOfComplement E2 (𝓡∂ 2) (𝓡∂ 4) ∞ f x := by
  let := chartedSpace C hC
  let := chartedSpace D hD
  apply IsImmersionAtOfComplement.mk_of_continuousAt hf splitFour.symm (c.chart x) (d.chart (f x))
    hx hfx (c.mem_maximalAtlas C hC x) (d.mem_maximalAtlas D hD (f x))
  intro u hu
  have hu' : (𝓡∂ 2).symm u ∈ (c.chart x).target ∧ u ∈ range (𝓡∂ 2) := by
    rwa [OpenPartialHomeomorph.extend_target] at hu
  have hcoord : ((𝓡∂ 2).symm u : E2) = u := (𝓡∂ 2).right_inv hu'.2
  let q : S := (c.chart x).symm ((𝓡∂ 2).symm u)
  have hq : (q : E2) ∈ c.ambient.source := (c.chart x).map_target hu'.1
  have hqval : (q : E2) = c.ambient.symm u := by
    rw [show (q : E2) = c.ambient.symm ((𝓡∂ 2).symm u) from
      halfspaceChart_symm_val x c.ambient c.cut hu'.1, hcoord]
  have huT : u ∈ c.ambient.target := by
    have h : ((𝓡∂ 2).symm u : E2) ∈ c.ambient.target := hu'.1
    rwa [hcoord] at h
  change ((d.chart (f x)) (f q) : E4) = splitFour.symm (u, 0)
  have hdval : ((d.chart (f x)) (f q) : E4) = d.ambient (f q) :=
    halfspaceChart_apply_val (f x) d.ambient d.cut (hmaps q hq)
  rw [hdval, hplane q hq, hqval, c.ambient.right_inv huT]
  rfl

end KnotHolonomy.Dots.Development.ImmersedCobordism
