import KnotHolonomy.Dots.Development.FlatCorrespondence.FamilyTemporalAnchor

/-! The actual temporal anchor depends locally on a fixed spatial path word.
The equality is uniform in the entire parameter variable, so its genuine native
time derivative inherits the same spatial germ without a mixed-derivative axiom. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {T : Type*} [TopologicalSpace T] {ι : Type*} {b : X}
  (C : SimplyConnectedOpenCover X ι) (p : (x : X) → Path.Homotopic.Quotient b x)
  (ρ : T → (FundamentalGroup X b →* SU2))
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] [ChartedSpace H T]
  (J : ModelWithCorners ℝ E H)

/-- Constant spatial word germs yield equality of the actual entire native
parameter one-forms, uniformly in parameter and tangent vector. -/
theorem familyTemporalAnchorForm_spatial_germ (i k : ι) {x : X}
    (hx : x ∈ C.baseSet i ∩ C.baseSet k) :
    ∀ᶠ y in 𝓝 x, familyTemporalAnchorForm C p ρ J i k y = familyTemporalAnchorForm C p ρ J i k x := by
  have h := frameChangeLoop_eventually_eq p (C.simplyConnected i) (C.simplyConnected k)
    (C.isOpen_baseSet i) (C.isOpen_baseSet k) hx
  filter_upwards [h] with y hy
  have he : (fun t => (familyRepresentationTransition C p ρ i k (y, t))⁻¹) =
      (fun t => (familyRepresentationTransition C p ρ i k (x, t))⁻¹) := by
    funext t
    change (ρ t (frameChangeLoop (localFrameAt p (C.simplyConnected i) y)
      (localFrameAt p (C.simplyConnected k) y)))⁻¹ = _
    rw [hy]
    rfl
  unfold familyTemporalAnchorForm
  rw [he]

end KnotHolonomy.Dots.Development.FlatCorrespondence
