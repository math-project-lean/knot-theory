import DG11R1005E4Linear
noncomputable section
set_option autoImplicit false
open Set DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1005
open KnotHolonomy.Dots.SharedGeometry
/-- Reversing the entire rank-four normal is orientation preserving.
This is distinct from a single-coordinate reflection. -/
theorem e4_antipodal_det :
 LinearMap.det (ContinuousLinearEquiv.neg ℝ : E4≃L[ℝ]E4).toLinearMap=1 := by
 have he:(ContinuousLinearEquiv.neg ℝ : E4≃L[ℝ]E4).toLinearMap=
   (-1:ℝ) • (LinearMap.id:E4→ₗ[ℝ]E4):=by
   ext v
   simp
 rw [he,LinearMap.det_smul,LinearMap.det_id]
 norm_num [E4]

theorem e4_antipodal_relative_identity :
 integralRelativeHomologyMap 4 ((ContinuousLinearEquiv.neg ℝ : E4≃L[ℝ]E4):C(E4,E4))
   (linear_puncture (ContinuousLinearEquiv.neg ℝ))=LinearMap.id := by
 apply e4_positive_linear
 rw [e4_antipodal_det]
 norm_num

/-- Actual retained relative homology is unchanged by switching f-g to g-f
in the rank-four normal target. No arbitrary source-chart orientation is fixed. -/
theorem e4_normal_reversal_map (L:E4≃L[ℝ]E4) :
 integralRelativeHomologyMap 4
   (((ContinuousLinearEquiv.neg ℝ:E4≃L[ℝ]E4):C(E4,E4)).comp (L:C(E4,E4)))
   ((linear_puncture (ContinuousLinearEquiv.neg ℝ)).comp (linear_puncture L)) =
 integralRelativeHomologyMap 4 (L:C(E4,E4)) (linear_puncture L) := by
 rw [integralRelativeHomologyMap_comp 4 (L:C(E4,E4))
   ((ContinuousLinearEquiv.neg ℝ:E4≃L[ℝ]E4):C(E4,E4))
   (linear_puncture L) (linear_puncture (ContinuousLinearEquiv.neg ℝ)),
   e4_antipodal_relative_identity]
 rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1005
