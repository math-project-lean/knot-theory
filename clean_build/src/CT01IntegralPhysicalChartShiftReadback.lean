import CT01IntegralPhysicalChartGenericShift
import CT01ActualPlaneCubeMark
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option quotPrecheck false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01IntegralPhysicalChartCompatibility
open CT01IntegralPositiveNativeChartGerm

section
open CT01ActualOrientationChartSeed CT01ActualPlaneCubeMark
variable {X : Type} [TopologicalSpace X] [T1Space X]
local notation "Plane2" => EuclideanSpace ℝ (Fin 2)

/-- The generic genuine pair map specializes literally to the original
physical chart-ball donor's translation, with proof irrelevance only. -/
theorem nativeChartShift_eq_original_chartShift (a b : Plane2) :
    nativeChartShift 2 a b = chartShift a b := rfl

theorem physicalChartToZero_readback_chartShift (e : OpenPartialHomeomorph X Plane2) (p : X)
    (hp : p ∈ e.source) (x : integralLocalHomology 2 p) :
    physicalChartToZero 2 e p hp x =
      chartShift (e p) 0 ((integralLocalHomologyOpenPartialHomeomorphIso 2 e p hp).hom.hom x) :=
  physicalChartToZero_readback_nativeChartShift 2 e p hp x

/-- A same physical local class has the same translation reading in two
native charts on the actual positive smooth overlap. -/
theorem physicalChartToZero_chartShift_positive_overlap (e f : OpenPartialHomeomorph X Plane2) (p : X)
    (he : p ∈ e.source) (hf : p ∈ f.source)
    (hd : DifferentiableAt ℝ (actualRelativeChartOverlap e f) (e p))
    (pos : 0 < LinearMap.det (fderiv ℝ (actualRelativeChartOverlap e f) (e p)).toLinearMap)
    (z : integralLocalHomology 2 p) :
    chartShift (e p) 0 ((integralLocalHomologyOpenPartialHomeomorphIso 2 e p he).hom.hom z) =
      chartShift (f p) 0 ((integralLocalHomologyOpenPartialHomeomorphIso 2 f p hf).hom.hom z) := by
  exact nativeChartShift_positive_overlap e f p he hf hd pos 1 (by simp) z

/-- The mark is the checked literal PlaneTwo cube (not an arbitrary primitive
class or a sign witness). Positive exact overlaps preserve this mark. -/
theorem physicalChart_literalPlaneTwo_positive_overlap (e f : OpenPartialHomeomorph X Plane2) (p : X)
    (he : p ∈ e.source) (hf : p ∈ f.source)
    (hd : DifferentiableAt ℝ (actualRelativeChartOverlap e f) (e p))
    (pos : 0 < LinearMap.det (fderiv ℝ (actualRelativeChartOverlap e f) (e p)).toLinearMap)
    (z : integralLocalHomology 2 p) :
    chartShift (e p) 0 ((integralLocalHomologyOpenPartialHomeomorphIso 2 e p he).hom.hom z) = literalPlaneTwo ↔
      chartShift (f p) 0 ((integralLocalHomologyOpenPartialHomeomorphIso 2 f p hf).hom.hom z) = literalPlaneTwo := by
  have h := physicalChartToZero_chartShift_positive_overlap e f p he hf hd pos z
  exact ⟨fun heq => h.symm.trans heq, fun heq => h.trans heq⟩
end

#print axioms nativeChartShift_eq_original_chartShift
#print axioms physicalChartToZero_readback_chartShift
#print axioms physicalChartToZero_chartShift_positive_overlap
#print axioms physicalChart_literalPlaneTwo_positive_overlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01IntegralPhysicalChartCompatibility
