import Outgoing727ActualAxisCoordinates
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109.SourceCapHalfspaceModel
def outgoing727AxisLinear : E2 →L[ℝ] E4 :=
  nativeCapModelCoordinates.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E2 E2)
theorem outgoing727_axis_plane_dim : dimH outgoing727AxisPlane≤(2 : ℝ≥0∞) := by
  have h := outgoing727AxisLinear.differentiable.dimH_range_le
  have hf : (outgoing727AxisLinear : E2→E4) = fun v=>nativeCapModelCoordinates (v,0) := by funext v; rfl
  rw [hf] at h
  simpa [outgoing727AxisPlane] using h
theorem outgoing727_axis_plane_volume : volume outgoing727AxisPlane=0 := by
  have hi : dimH outgoing727AxisPlane<(4 : ℝ≥0∞) :=
    outgoing727_axis_plane_dim.trans_lt (by norm_num)
  have hhaar := isAddHaarMeasure_hausdorffMeasure (E:=E4)
  haveI : (Measure.hausdorffMeasure (4 : ℝ) : Measure E4).IsAddHaarMeasure := by
    simpa using hhaar
  have ac : (volume : Measure E4) ≪ Measure.hausdorffMeasure (4 : ℝ) :=
    Measure.absolutelyContinuous_isAddHaarMeasure _ _
  exact measure_zero_of_dimH_lt (d:=(4 : NNReal)) ac hi
#print axioms outgoing727_axis_plane_dim
#print axioms outgoing727_axis_plane_volume
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
