import Gauge1097Determinant
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry983
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

theorem gauge1097_preserving (a:ℝ):
 MeasurePreserving (retained950NativeGauge a) (volume:Measure (Model 4)) volume ∧
 MeasurePreserving (retained950NativeGauge a).symm (volume:Measure (Model 4)) volume :=by
 have generic (e:Model 4≃L[ℝ]Model 4) (h:|e.toLinearMap.det|=1):
  MeasurePreserving e (volume:Measure (Model 4)) volume:=by
  refine ⟨e.continuous.measurable,?_⟩
  have ne:e.toLinearMap.det≠0:=by
   intro eq
   simp [eq] at h
  have eq:=Measure.map_linearMap_addHaar_eq_smul_addHaar (volume:Measure (Model 4)) ne
  have cf:(e:Model 4→Model 4)=(e.toLinearMap:Model 4→Model 4):=by funext x; rfl
  rw [cf]
  simpa only [abs_inv,h,inv_one,ENNReal.ofReal_one,one_smul] using eq
 exact ⟨generic _ (gauge1097_abs_det a).1,generic _ (gauge1097_abs_det a).2⟩
#print axioms gauge1097_preserving
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry983
