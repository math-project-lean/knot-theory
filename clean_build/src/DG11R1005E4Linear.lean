import DG11R1005JointV2
noncomputable section
set_option autoImplicit false
open Set DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1005
open KnotHolonomy.Dots.SharedGeometry

theorem linear_puncture (L:E4≃L[ℝ]E4) : MapsTo L ({(0:E4)}ᶜ) ({(0:E4)}ᶜ) :=
 fun _ hx h=>hx (L.injective (h.trans L.map_zero.symm))

/-- Actual original integral relative homology, not a newly defined determinant proxy. -/
theorem e4_linear_relative_degree (L:E4≃L[ℝ]E4) :
 integralRelativeHomologyMap 4 (L:C(E4,E4)) (linear_puncture L) =
 (SignType.sign (LinearMap.det L.toLinearMap):ℤ) • LinearMap.id := by
 have hd:Module.finrank ℝ E4=4:=by simp [E4]
 have h:=integralRelativeHomologyMap_linearEquiv_eq_det_sign L
 rw [hd] at h
 exact h

theorem e4_positive_linear (L:E4≃L[ℝ]E4) (h:0<LinearMap.det L.toLinearMap) :
 integralRelativeHomologyMap 4 (L:C(E4,E4)) (linear_puncture L)=LinearMap.id := by
 rw [e4_linear_relative_degree,sign_pos h]
 simp

theorem e4_negative_linear (L:E4≃L[ℝ]E4) (h:LinearMap.det L.toLinearMap<0) :
 integralRelativeHomologyMap 4 (L:C(E4,E4)) (linear_puncture L)= -LinearMap.id := by
 rw [e4_linear_relative_degree,sign_neg h]
 simp
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1005
#check DifferentialGeometry.Topology.integralRelativeHomologyMap_comp
#check ContinuousLinearEquiv.neg
