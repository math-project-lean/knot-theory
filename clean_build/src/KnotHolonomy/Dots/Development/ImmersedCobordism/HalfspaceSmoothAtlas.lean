import KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceRestriction

/-!
# Gluing actual ambient half-space charts

Compatibility is proved from smoothness of actual ambient transition maps. It is
not supplied as a field. The manifold retains the literal subtype topology.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
variable {n : ℕ} [NeZero n] {S : Set (EN n)}
local instance : Coe (EuclideanHalfSpace n) (EN n) := ⟨fun x => x.val⟩

/-- Actual ambient chart data cutting out the domain locally. No atlas compatibility,
manifold instance, boundary identification or immersion conclusion is assumed. -/
structure AmbientHalfspaceChart (S : Set (EN n)) where
  ambient : OpenPartialHomeomorph (EN n) (EN n)
  smooth : ContDiffOn ℝ ∞ ambient ambient.source
  smooth_symm : ContDiffOn ℝ ∞ ambient.symm ambient.target
  cut : ∀ x ∈ ambient.source, x ∈ S ↔ 0 ≤ ambient x 0

def AmbientHalfspaceChart.chart (c : AmbientHalfspaceChart S) (x₀ : S) :
    OpenPartialHomeomorph S (EuclideanHalfSpace n) := halfspaceChart x₀ c.ambient c.cut

/-- The ambient extension of every coordinate change is the genuine smooth ambient transition. -/
theorem transition_contDiffOn (c d : AmbientHalfspaceChart S) (x₀ x₁ : S) :
    ContDiffOn ℝ ∞ ((𝓡∂ n) ∘ ((c.chart x₀).symm.trans (d.chart x₁)) ∘ (𝓡∂ n).symm)
      ((𝓡∂ n).symm ⁻¹' ((c.chart x₀).symm.trans (d.chart x₁)).source ∩ range (𝓡∂ n)) := by
  let D := (𝓡∂ n).symm ⁻¹' ((c.chart x₀).symm.trans (d.chart x₁)).source ∩ range (𝓡∂ n)
  have hcoord : ∀ v ∈ D, ((𝓡∂ n).symm v : EN n) = v := by
    intro v hv
    exact (𝓡∂ n).right_inv hv.2
  have hfirst : D ⊆ c.ambient.target := by
    intro v hv
    have h : ((𝓡∂ n).symm v : EN n) ∈ c.ambient.target := hv.1.1
    rwa [hcoord v hv] at h
  have hsecond : MapsTo c.ambient.symm D d.ambient.source := by
    intro v hv
    have h : ((c.chart x₀).symm ((𝓡∂ n).symm v) : EN n) ∈ d.ambient.source := hv.1.2
    have hcval : ((c.chart x₀).symm ((𝓡∂ n).symm v) : EN n) = c.ambient.symm ((𝓡∂ n).symm v) :=
      halfspaceChart_symm_val x₀ c.ambient c.cut hv.1.1
    rw [hcval, hcoord v hv] at h
    exact h
  have hreg : ContDiffOn ℝ ∞ (d.ambient ∘ c.ambient.symm) D :=
    d.smooth.comp (c.smooth_symm.mono hfirst) hsecond
  apply hreg.congr
  intro v hv
  change ((d.chart x₁) ((c.chart x₀).symm ((𝓡∂ n).symm v)) : EN n) =
    d.ambient (c.ambient.symm v)
  have hv0 : (𝓡∂ n).symm v ∈ (c.chart x₀).target := hv.1.1
  have hv1 : (c.chart x₀).symm ((𝓡∂ n).symm v) ∈ (d.chart x₁).source := hv.1.2
  have hdval : ((d.chart x₁) ((c.chart x₀).symm ((𝓡∂ n).symm v)) : EN n) =
      d.ambient ((c.chart x₀).symm ((𝓡∂ n).symm v)) :=
    halfspaceChart_apply_val x₁ d.ambient d.cut hv1
  have hcval : ((c.chart x₀).symm ((𝓡∂ n).symm v) : EN n) = c.ambient.symm ((𝓡∂ n).symm v) :=
    halfspaceChart_symm_val x₀ c.ambient c.cut hv0
  rw [hdval, hcval, hcoord v hv]

/-- A covering family of actual ambient cuts supplies a half-space atlas on the
existing subtype topology. Each fallback point is used only outside a chart source. -/
@[instance_reducible] def chartedSpace (C : S → AmbientHalfspaceChart S)
    (hC : ∀ x : S, (x : EN n) ∈ (C x).ambient.source) :
    ChartedSpace (EuclideanHalfSpace n) S where
  atlas := range (fun x : S => (C x).chart x)
  chartAt x := (C x).chart x
  mem_chart_source x := hC x
  chart_mem_atlas x := ⟨x, rfl⟩

/-- All transitions of the constructed atlas are proved C∞. -/
theorem isManifold (C : S → AmbientHalfspaceChart S)
    (hC : ∀ x : S, (x : EN n) ∈ (C x).ambient.source) :
    letI := chartedSpace C hC
    IsManifold (𝓡∂ n) ∞ S := by
  let := chartedSpace C hC
  apply isManifold_of_contDiffOn
  rintro e e' ⟨x, rfl⟩ ⟨y, rfl⟩
  exact transition_contDiffOn (C x) (C y) x y

end KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
