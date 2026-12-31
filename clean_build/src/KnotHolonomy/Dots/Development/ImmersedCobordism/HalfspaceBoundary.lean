import KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceSmoothAtlas

/-! # The constructed model boundary is the actual subtype's ambient frontier -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
variable {n : ℕ} [NeZero n] {S : Set (EN n)}
local instance : Coe (EuclideanHalfSpace n) (EN n) := ⟨fun x => x.val⟩

/-- The cut equation is an actual local image relation for the ambient chart. -/
theorem AmbientHalfspaceChart.isImage (c : AmbientHalfspaceChart S) :
    c.ambient.IsImage S (range (𝓡∂ n)) := by
  intro x hx
  simpa only [range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq] using (c.cut x hx).symm

/-- Preferred extended charts are exactly the actual ambient charts on the subtype. -/
theorem extChartAt_apply (C : S → AmbientHalfspaceChart S)
    (hC : ∀ x : S, (x : EN n) ∈ (C x).ambient.source) (x : S) :
    letI := chartedSpace C hC
    extChartAt (𝓡∂ n) x x = (C x).ambient x := by
  let := chartedSpace C hC
  change ((C x).chart x x : EN n) = (C x).ambient x
  exact halfspaceChart_apply_val x (C x).ambient (C x).cut (hC x)

/-- The open chart target, not an assumed boundary certificate, transfers ambient interiors. -/
theorem isInteriorPoint_iff (C : S → AmbientHalfspaceChart S)
    (hC : ∀ x : S, (x : EN n) ∈ (C x).ambient.source) (x : S) :
    letI := chartedSpace C hC
    (𝓡∂ n).IsInteriorPoint x ↔ (x : EN n) ∈ interior S := by
  let := chartedSpace C hC
  change extChartAt (𝓡∂ n) x x ∈ interior (range (𝓡∂ n)) ↔ _
  rw [extChartAt_apply C hC x]
  exact (C x).isImage.interior.apply_mem_iff (hC x)

/-- The model boundary coincides with the actual ambient frontier on every subtype point. -/
theorem isBoundaryPoint_iff (C : S → AmbientHalfspaceChart S)
    (hC : ∀ x : S, (x : EN n) ∈ (C x).ambient.source) (x : S) :
    letI := chartedSpace C hC
    (𝓡∂ n).IsBoundaryPoint x ↔ (x : EN n) ∈ frontier S := by
  let := chartedSpace C hC
  change extChartAt (𝓡∂ n) x x ∈ frontier (range (𝓡∂ n)) ↔ _
  rw [extChartAt_apply C hC x]
  exact (C x).isImage.frontier.apply_mem_iff (hC x)

theorem boundary_eq_frontier (C : S → AmbientHalfspaceChart S)
    (hC : ∀ x : S, (x : EN n) ∈ (C x).ambient.source) :
    letI := chartedSpace C hC
    (𝓡∂ n).boundary S = Subtype.val ⁻¹' frontier S := by
  let := chartedSpace C hC
  ext x
  exact isBoundaryPoint_iff C hC x

end KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
