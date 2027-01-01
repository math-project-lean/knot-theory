import ReferenceFields
import P044CompensatedSurfaceIntegrability
import P044SurfaceSeamMeasure

/-! Explicit cut-independence of BOTH full original signed end integrals.
The strict-tail zero premise is supplied by the proved PH04/PH05 reference
relation for each actual original solution. Finite bands stay in the
original integral; equality is proved by support, never by deleting them. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
open Set Function Filter Manifold MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044SurfaceCut
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts ASDNormalConventions
open P044Compensated P044ReferenceAxis P044OriginalSurface

/-- A true source-measure support identity, for an arbitrary scalar on
the actual original two-dimensional end parameter space. -/
theorem signed_end_cut_integral (f : Model 2 → ℝ) (T : ℝ) (hT : 1 < T)
    (htail : ∀ z, 1 < z 1 → f z = 0) :
    (∫ z in endParameterRegion ∩ {z | z 1 < T}, f z) =
      ∫ z in endParameterRegion, f z := by
  have hcut : MeasurableSet {z : Model 2 | z 1 < T} :=
    (isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const).measurableSet
  have hsupport : ∀ z : Model 2, z ∉ {z | z 1 < T} → f z = 0 := by
    intro z hz
    apply htail z
    exact lt_of_lt_of_le hT (le_of_not_gt hz)
  have h := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := volume.restrict endParameterRegion) hsupport
  rw [Measure.restrict_restrict hcut] at h
  simpa only [inter_comm] using h

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (a : (Knot036.ReferenceFields.Solution S))

include hAb a

theorem original_normalized_end_tail_zero (side : Bool) (z : Model 2) (hz : 1 < z 1) :
    cFormEndDensity S.completion (fun p => -referenceAxisCurvature S hS p) side z = 0 := by
  letI := S.completion.surfaceCharts
  have hzero := original_axis_surfaceEnd_zero S hS hAb a side z hz
  unfold cFormEndDensity
  dsimp only
  rw [hzero]
  simp

theorem both_original_full_signed_end_cut_independent (side : Bool) (T : ℝ) (hT : 1 < T) :
    (∫ z in endParameterRegion ∩ {z | z 1 < T},
      cFormEndDensity S.completion (fun p => -referenceAxisCurvature S hS p) side z) =
      ∫ z in endParameterRegion,
        cFormEndDensity S.completion (fun p => -referenceAxisCurvature S hS p) side z :=
  signed_end_cut_integral _ T hT (original_normalized_end_tail_zero S hS hAb a side)

/-- Cut boundaries themselves have zero original parameter measure. -/
theorem original_cut_seam_null (T : ℝ) :
    volume {z : Model 2 | z 1 = T} = 0 := P044SurfaceSeams.time_cut_volume_zero T
#print axioms signed_end_cut_integral
#print axioms both_original_full_signed_end_cut_independent
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044SurfaceCut
