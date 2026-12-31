import KnotHolonomy.Dots.Development.SphereIntegration.TubeArclengthSpatialIntegral
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceL2Extension

/-! Genuine local L2 pullback to ordinary Spatial volume, with explicit zero
extension outside the actual coordinate region and exact a.e. representatives. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace ENNReal
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection SU2OneForm
attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- Literal pullback on the genuine local chart and zero elsewhere. -/
def regularArclengthFunction (K : Representative) (c : Circle) (R : ℝ)
    (U : WholeRegularSourceL2 K R) : EuclideanSpace ℝ (Fin 3) → RealForm :=
  (tubeArclengthSpatialRegion K c R).indicator
    (fun v => U ((tubeArclengthSpatialChart K c).symm v))

/-- Genuine L2 admission follows from the exact actual volume pushforward. -/
theorem regularArclengthFunction_memLp (K : Representative) (c : Circle) (R : ℝ)
    (U : WholeRegularSourceL2 K R) :
    MemLp (regularArclengthFunction K c R U) 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
  apply (memLp_indicator_iff_restrict (tubeArclengthSpatialRegion_isOpen K c R).measurableSet).mpr
  exact ((Lp.memLp U).restrict _).comp_measurePreserving (tubeArclengthSpatialChart_measurePreserving K c R)

/-- Actual ordinary Spatial L2 quotient class, without inventing a new weak domain. -/
def regularArclengthL2 (K : Representative) (c : Circle) (R : ℝ)
    (U : WholeRegularSourceL2 K R) : Lp RealForm 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
  (regularArclengthFunction_memLp K c R U).toLp (regularArclengthFunction K c R U)

theorem regularArclengthL2_ae (K : Representative) (c : Circle) (R : ℝ)
    (U : WholeRegularSourceL2 K R) :
    regularArclengthL2 K c R U =ᵐ[volume] regularArclengthFunction K c R U :=
  (regularArclengthFunction_memLp K c R U).coeFn_toLp

/-- Local restriction and exact chart volume transport are contractions on the actual L2 norm. -/
theorem regularArclengthL2_norm_le (K : Representative) (c : Circle) (R : ℝ)
    (U : WholeRegularSourceL2 K R) : ‖regularArclengthL2 K c R U‖ ≤ ‖U‖ := by
  rw [regularArclengthL2,Lp.norm_toLp,regularArclengthFunction,
    eLpNorm_indicator_eq_eLpNorm_restrict (tubeArclengthSpatialRegion_isOpen K c R).measurableSet]
  change (eLpNorm ((U : Source → RealForm) ∘ (tubeArclengthSpatialChart K c).symm) 2
    (volume.restrict (tubeArclengthSpatialRegion K c R))).toReal ≤ ‖U‖
  rw [eLpNorm_comp_measurePreserving ((Lp.memLp U).restrict _).aestronglyMeasurable
    (tubeArclengthSpatialChart_measurePreserving K c R),Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp U).eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
