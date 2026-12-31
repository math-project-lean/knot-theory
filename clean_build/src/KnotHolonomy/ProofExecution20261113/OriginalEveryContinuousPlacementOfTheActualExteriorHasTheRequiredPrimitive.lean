import KnotHolonomy.ProofExecution20261113.OriginalThePunctureAndEveryDoublePointGiveExactlyTheDisjointExteriorHoles
import KnotHolonomy.ProofExecution20261113.OriginalAllChartHolesPreserveOneExteriorPrimitiveWithItsOverlapConstants

noncomputable section
open Set Filter
open scoped Classical _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open KnotHolonomy.Unknotting.KnotType (Representative)
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Dots.Development.ImmersedCobordism
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000
open KnotHolonomy.ProofExecution20261113.OriginalThePunctureAndEveryDoublePointGiveExactlyTheDisjointExteriorHoles
  (the_puncture_and_every_double_point_give_exactly_the_disjoint_exterior_holes)
open KnotHolonomy.ProofExecution20261113.OriginalAllChartHolesPreserveOneExteriorPrimitiveWithItsOverlapConstants
  (all_chart_holes_preserve_one_exterior_primitive_with_its_overlap_constants)

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryContinuousPlacementOfTheActualExteriorHasTheRequiredPrimitive

universe u v

theorem every_continuous_placement_of_the_actual_exterior_has_the_required_primitive :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let U := interior (PuncturedSpace d) \ ⋃ y, gluingInnerClosed d y
    ∀ {Y : Type u} [TopologicalSpace Y] (g : E4 → Y), ContinuousOn g U →
    ∀ {ι : Type v} (O : ι → Set Y) (p : ι → Y → ℝ),
      (∀ i, IsOpen (O i)) → (∀ x ∈ U, ∃ i, g x ∈ O i) →
      (∀ i j y, y ∈ O i → y ∈ O j →
        ∀ᶠ z in 𝓝 y, p i z - p j z = p i y - p j y) →
      ∃ F : E4 → ℝ, (∀ i x, x ∈ U → g x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i (g y) - p i (g x)) ∧
        ∀ y : ActualDoublePoint d,
          let V := (disjointDoublePointSites d y).chart ''
            Metric.ball (0 : E4) (disjointDoublePointSites d y).radius
          IsConnected (U ∩ V) ∧ ∀ h : E4 → ℝ,
            (∀ x ∈ U ∩ V, ∀ᶠ z in 𝓝 x, h z - h x = F z - F x) →
            ∃ c : ℝ, ∀ x ∈ U ∩ V, h x = F x + c := by
  intro K d U Y _ g hg ι O p ho hcover hdiff
  let e : Option (ActualDoublePoint d) → OpenPartialHomeomorph E4 E4 :=
    fun i => i.elim (punctureGeometry d).chart (fun y => (disjointDoublePointSites d y).chart)
  let a : Option (ActualDoublePoint d) → ℝ :=
    fun i => i.elim (punctureGeometry d).radius (gluingInnerRadius d)
  let b : Option (ActualDoublePoint d) → ℝ :=
    fun i => i.elim ((punctureGeometry d).radius + globalCollarWidth d)
      (fun y => (disjointDoublePointSites d y).radius)
  let C : Option (ActualDoublePoint d) → Set E4 :=
    fun i => e i '' Metric.closedBall (0 : E4) (a i)
  obtain ⟨hr, hs, hv, hd, heq, _⟩ :=
    the_puncture_and_every_double_point_give_exactly_the_disjoint_exterior_holes d
  change Metric.ball (0 : E4) 1 \ ⋃ i, C i = U at heq
  rw [← heq] at hg hcover ⊢
  obtain ⟨F, hF, hoverlap⟩ :=
    all_chart_holes_preserve_one_exterior_primitive_with_its_overlap_constants
      e a b hr hs hv hd g hg O p ho hcover hdiff
  exact ⟨F, hF, fun y => hoverlap (some y)⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let U := interior (PuncturedSpace d) \ ⋃ y, gluingInnerClosed d y
    ∀ {Y : Type u} [TopologicalSpace Y] (g : E4 → Y), ContinuousOn g U →
    ∀ {ι : Type v} (O : ι → Set Y) (p : ι → Y → ℝ),
      (∀ i, IsOpen (O i)) → (∀ x ∈ U, ∃ i, g x ∈ O i) →
      (∀ i j y, y ∈ O i → y ∈ O j →
        ∀ᶠ z in 𝓝 y, p i z - p j z = p i y - p j y) →
      ∃ F : E4 → ℝ, (∀ i x, x ∈ U → g x ∈ O i →
        ∀ᶠ y in 𝓝 x, F y - F x = p i (g y) - p i (g x)) ∧
        ∀ y : ActualDoublePoint d,
          let V := (disjointDoublePointSites d y).chart ''
            Metric.ball (0 : E4) (disjointDoublePointSites d y).radius
          IsConnected (U ∩ V) ∧ ∀ h : E4 → ℝ,
            (∀ x ∈ U ∩ V, ∀ᶠ z in 𝓝 x, h z - h x = F z - F x) →
            ∃ c : ℝ, ∀ x ∈ U ∩ V, h x = F x + c := every_continuous_placement_of_the_actual_exterior_has_the_required_primitive.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalEveryContinuousPlacementOfTheActualExteriorHasTheRequiredPrimitive
