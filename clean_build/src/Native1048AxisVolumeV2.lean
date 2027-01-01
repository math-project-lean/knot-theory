import Selected1044NativeMetric
import Mathlib.Topology.MetricSpace.HausdorffDimension
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory
open scoped ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109.SourceCapHalfspaceModel
open Geometry.GG02
open Geometry.GG02.FieldTransport809

def native1048AxisRange : Set E4 := range (fun v : E2 => nativeCapModelCoordinates (v,0))
def native1048AxisLinear : E2 →L[ℝ] E4 :=
 nativeCapModelCoordinates.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E2 E2)

theorem native1048_axis_range_volume : volume native1048AxisRange = 0 := by
 have h := native1048AxisLinear.differentiable.dimH_range_le
 have hf : (native1048AxisLinear : E2 → E4) = fun v => nativeCapModelCoordinates (v,0) := by funext v; rfl
 rw [hf] at h
 have dim : dimH native1048AxisRange ≤ (2 : ℝ≥0∞) := by simpa [native1048AxisRange] using h
 have hi : dimH native1048AxisRange < (4 : ℝ≥0∞) := dim.trans_lt (by norm_num)
 have hhaar := isAddHaarMeasure_hausdorffMeasure (E := E4)
 let : (Measure.hausdorffMeasure (4 : ℝ) : Measure E4).IsAddHaarMeasure := by simpa using hhaar
 have ac : (volume : Measure E4) ≪ Measure.hausdorffMeasure (4 : ℝ) :=
  Measure.absolutelyContinuous_isAddHaarMeasure _ _
 exact measure_zero_of_dimH_lt (d := (4 : NNReal)) ac hi

theorem native1048_normal_plane_range : native949NormalPlane = native1048AxisRange := by
 ext z
 constructor
 · intro hz
   have hn : (nativeCapModelCoordinates.symm z).2 = 0 := by
    ext i
    fin_cases i
    · exact hz.1
    · exact hz.2
   refine ⟨(nativeCapModelCoordinates.symm z).1, ?_⟩
   apply nativeCapModelCoordinates.symm.injective
   rw [ContinuousLinearEquiv.symm_apply_apply]
   exact Prod.ext rfl hn.symm
 · rintro ⟨v,rfl⟩
   exact ⟨rfl,rfl⟩

theorem native1048_normal_plane_volume : volume native949NormalPlane = 0 := by
 rw [native1048_normal_plane_range]
 exact native1048_axis_range_volume
#print axioms native1048_normal_plane_volume
end KnotHolonomy.ContractRevision20261117.SourceForward0306
