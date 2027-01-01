import KnotHolonomy.ContractRevision20261109.SourceActualNormalQuotientMeasure
import KnotHolonomy.P002I02.OriginalPhysicalMeasure
import KnotHolonomy.P002I02.OriginalNativeCoverTopology

/-! The original normal finite-cover measure, pushed into the SAME full
physical completion. The original quotient producer supplies the complement
identity; its proved off-axis support gives the full chart identity. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 100000
open Set Function MeasureTheory
open scoped Topology ENNReal Manifold
namespace P053.RetainedMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261109.SourceActualNormalQuotientMeasure

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace
include hS

theorem normalBase_full_map_with_point
    (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d) :
    Measure.map (ASDGeometry.uniformizingMap S.completion n (S.atlas.charts s).chart)
      (actualNormalBaseMeasure S s) =
        (originalFullMeasure S).restrict (S.atlas.charts s).chart.chart.target := by
  have hOff : ∀ᵐ z ∂actualNormalBaseMeasure S s,
      z ∈ ASDAdjoint.OffAxisSource n (S.atlas.charts s).chart := by
    rw [actualNormalBaseMeasure_offAxis]
    exact ae_restrict_mem (S.atlas.charts s).offAxis_open.measurableSet
  have hi := originalInclusion_measurableEmbedding S
  have hp := actualNormalProjection_measurable S q0 s
  calc
    _ = Measure.map ((originalInclusion S) ∘ actualNormalProjection S q0 s)
        (actualNormalBaseMeasure S s) := by
      apply Measure.map_congr
      filter_upwards [hOff] with z hz
      exact (congrArg (originalInclusion S)
        (actualNormalProjection_at_cover S q0 s ⟨z,hz⟩)).symm
    _ = Measure.map (originalInclusion S)
        (Measure.map (actualNormalProjection S q0 s) (actualNormalBaseMeasure S s)) :=
      (Measure.map_map hi.measurable hp).symm
    _ = Measure.map (originalInclusion S)
        (S.measure.restrict (actualNormalPhysicalPatch S s)) :=
      congrArg (Measure.map (originalInclusion S)) (actualNormalBaseMeasure_map S hS q0 s)
    _ = _ := (hi.restrict_map S.measure (S.atlas.charts s).chart.chart.target).symm

theorem normalBase_full_map (s : Completion.Surface d) :
    Measure.map (ASDGeometry.uniformizingMap S.completion n (S.atlas.charts s).chart)
      (actualNormalBaseMeasure S s) =
        (originalFullMeasure S).restrict (S.atlas.charts s).chart.chart.target := by
  classical
  by_cases h : Nonempty (ASDGeometry.Complement S.completion)
  · exact normalBase_full_map_with_point S hS (Classical.choice h) s
  · letI : IsEmpty (ASDGeometry.Complement S.completion) := not_nonempty_iff.mp h
    have hOff : ASDAdjoint.OffAxisSource n (S.atlas.charts s).chart = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact isEmptyElim (ASDAdjoint.coverPoint n (S.atlas.charts s).chart ⟨z,hz⟩)
    have hBase : actualNormalBaseMeasure S s = 0 := by
      rw [actualNormalBaseMeasure_offAxis,hOff,Measure.restrict_empty]
    have hMeasure : S.measure = 0 := Subsingleton.elim _ _
    rw [hBase,Measure.map_zero,originalFullMeasure,hMeasure,Measure.map_zero,Measure.restrict_zero]

theorem normalBase_full_footprint (s : Completion.Surface d) :
    Measure.map (ASDGeometry.uniformizingMap S.completion n (S.atlas.charts s).chart)
      (actualNormalBaseMeasure S s) =
        (originalFullMeasure S).restrict
          (ASDGeometry.uniformizingMap S.completion n (S.atlas.charts s).chart ''
            ASDGeometry.uniformizingSource S.completion n (S.atlas.charts s).chart) := by
  rw [originalUniformizingMap_image_source n (S.atlas.charts s).positive_order]
  exact normalBase_full_map S hS s

end P053.RetainedMeasure
#print axioms P053.RetainedMeasure.normalBase_full_map
#print axioms P053.RetainedMeasure.normalBase_full_footprint
