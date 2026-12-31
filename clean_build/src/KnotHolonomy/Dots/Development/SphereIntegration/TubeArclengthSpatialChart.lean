import KnotHolonomy.Dots.Development.SphereIntegration.ArclengthSpatialCoordinates

/-! The actual source chart into ordinary Euclidean Spatial coordinates, with exact volume. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold MeasureTheory
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

def tubeArclengthSpatialChart (K : Representative) (c : Circle) :
    OpenPartialHomeomorph Source (EuclideanSpace ℝ (Fin 3)) :=
  (tubeArclengthSourceChart K c).transHomeomorph arclengthSpatialCoordinates.toHomeomorph

theorem tubeArclengthSpatialChart_apply (K : Representative) (c : Circle) (x : Source) :
    tubeArclengthSpatialChart K c x = WithLp.toLp 2 ![tubeArclengthChart K c x.1, x.2 0, x.2 1] := rfl

theorem tubeArclengthSpatialChart_symm_apply (K : Representative) (c : Circle)
    (v : EuclideanSpace ℝ (Fin 3)) :
    (tubeArclengthSpatialChart K c).symm v =
      ((tubeArclengthChart K c).symm (v 0), WithLp.toLp 2 ![v 1, v 2]) := rfl

theorem tubeArclengthSpatialChart_source (K : Representative) (c : Circle) :
    (tubeArclengthSpatialChart K c).source = {x : Source | x.1 ∈ tubeLongitudeArc c} :=
  tubeArclengthSourceChart_source K c

theorem tubeArclengthSpatialChart_target (K : Representative) (c : Circle) :
    (tubeArclengthSpatialChart K c).target =
      {v : EuclideanSpace ℝ (Fin 3) | v 0 ∈ (tubeArclengthChart K c).target} := by
  ext v
  change (v 0 ∈ (tubeArclengthChart K c).target ∧ _ ∈ (Set.univ : Set E2)) ↔ _
  simp only [Set.mem_univ, and_true, Set.mem_ofPred_eq]

theorem tubeArclengthSpatialChart_contMDiffAt (K : Representative) (c : Circle) {x : Source}
    (hx : x ∈ (tubeArclengthSpatialChart K c).source) :
    ContMDiffAt sourceModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (tubeArclengthSpatialChart K c) x :=
  arclengthSpatialCoordinates.contDiff.contDiffAt.contMDiffAt.comp x
    (tubeArclengthSourceChart_contMDiffAt K c hx)

theorem tubeArclengthSpatialChart_symm_contMDiff (K : Representative) (c : Circle) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) sourceModel ∞ (tubeArclengthSpatialChart K c).symm :=
  (tubeArclengthSourceParam_contMDiff K c).comp arclengthSpatialCoordinates.symm.contDiff.contMDiff

/-- The genuine derivative maps the positive source frame to the ordered root Spatial basis. -/
theorem tubeArclengthSpatialChart_frame (K : Representative) (c : Circle) {x : Source}
    (hx : x ∈ (tubeArclengthSpatialChart K c).source) (i : Fin 3) :
    mvfderiv sourceModel (tubeArclengthSpatialChart K c) x (tubeCartesianSourceFrame K x i) =
      EuclideanSpace.single i 1 := by
  have hf := (tubeArclengthSourceChart_contMDiffAt K c hx).mdifferentiableAt (by simp)
  have hg := (arclengthSpatialCoordinates.differentiableAt (x := tubeArclengthSourceChart K c x)).mdifferentiableAt
  have h := mvfderiv_comp_apply x hg hf (tubeCartesianSourceFrame K x i)
  rw [mvfderiv_eq_fderiv, arclengthSpatialCoordinates.fderiv] at h
  change mvfderiv sourceModel (tubeArclengthSpatialChart K c) x (tubeCartesianSourceFrame K x i) =
    arclengthSpatialCoordinates (mvfderiv sourceModel (tubeArclengthSourceChart K c) x
      (tubeCartesianSourceFrame K x i)) at h
  rw [tubeArclengthSourceChart_frame K c hx, arclengthSpatialCoordinates_basis] at h
  exact h

/-- A genuine open Spatial cylinder with the unchanged normal radius. -/
def tubeArclengthSpatialRegion (K : Representative) (c : Circle) (R : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  arclengthSpatialCoordinates.symm ⁻¹'
    ((tubeArclengthChart K c).target ×ˢ Metric.ball (0 : E2) R)

theorem tubeArclengthSpatialRegion_isOpen (K : Representative) (c : Circle) (R : ℝ) :
    IsOpen (tubeArclengthSpatialRegion K c R) :=
  ((tubeArclengthChart K c).open_target.prod Metric.isOpen_ball).preimage arclengthSpatialCoordinates.symm.continuous

/-- Exact native measure transfer to ordinary Spatial volume, including the normal axis. -/
theorem tubeArclengthSpatialChart_measurePreserving (K : Representative) (c : Circle) (R : ℝ) :
    MeasurePreserving (tubeArclengthSpatialChart K c).symm
      (volume.restrict (tubeArclengthSpatialRegion K c R))
      ((regularTubeSourceMeasure K R).restrict {x : Source | x.1 ∈ tubeLongitudeArc c}) := by
  have hm : MeasurePreserving arclengthSpatialCoordinates.symm :=
    arclengthSpatialCoordinates_measurePreserving.symm arclengthSpatialCoordinates.toHomeomorph.toMeasurableEquiv
  have hr := hm.restrict_preimage (s := (tubeArclengthChart K c).target ×ˢ Metric.ball (0 : E2) R)
    ((tubeArclengthChart K c).open_target.measurableSet.prod Metric.isOpen_ball.measurableSet)
  have he : (volume : Measure (ℝ × E2)).restrict
      ((tubeArclengthChart K c).target ×ˢ Metric.ball (0 : E2) R) =
      ((volume : Measure ℝ).restrict (tubeArclengthChart K c).target).prod
        ((volume : Measure E2).restrict (Metric.ball 0 R)) := (Measure.prod_restrict _ _).symm
  rw [he] at hr
  exact (tubeArclengthSourceParam_measurePreserving K c R).comp hr

end KnotHolonomy.Dots.Development.SphereIntegration
