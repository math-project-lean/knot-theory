import DG11R1013SourceProduct
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1013
open PD05 GC01

theorem signedTarget_positive (s:ℝ) (hs:s^2=1) :
 0<LinearMap.det (actualPointOrientationCorrectionIso s hs).toLinearMap*s :=
 actualPointOrientationCorrection_det_pos s hs

theorem signedTarget_puncture (s:ℝ) (hs:s^2=1) :
 MapsTo (actualPointOrientationCorrectionIso s hs) ({(0:RawDoubleCoords)}ᶜ) ({(0:RawDoubleCoords)}ᶜ) :=
 fun _ hx h=>hx ((actualPointOrientationCorrectionIso s hs).injective
   (h.trans (actualPointOrientationCorrectionIso s hs).map_zero.symm))

/-- The correction used in the ORIGINAL signed PN atlas, on original local
integral homology. Its sign is derived from the native calibration. -/
theorem signedTarget_relative_action (s:ℝ) (hs:s^2=1) :
 integralRelativeHomologyMap 4 (actualPointOrientationCorrectionIso s hs:C(RawDoubleCoords,RawDoubleCoords))
   (signedTarget_puncture s hs) = (SignType.sign s:ℤ) • LinearMap.id := by
 have hd:Module.finrank ℝ RawDoubleCoords=4:=by simp [RawDoubleCoords]
 have h:=integralRelativeHomologyMap_linearEquiv_eq_det_sign (actualPointOrientationCorrectionIso s hs)
 rw [hd,same_sign_of_mul_pos _ _ (signedTarget_positive s hs)] at h
 exact h

theorem signedTarget_negative_readback (s:ℝ) (hs:s^2=1) (neg:s<0) (v:RawDoubleCoords) :
 actualPointOrientationCorrectionIso s hs v=signedSeamReflection4 v := by
 change actualPointOrientationCorrection s v=signedSeamReflection4 v
 rw [actualPointOrientationCorrection,ite_eq_right (not_lt.mpr (le_of_lt neg))]

theorem signedTarget_negative_action (s:ℝ) (hs:s^2=1) (neg:s<0) :
 integralRelativeHomologyMap 4 (actualPointOrientationCorrectionIso s hs:C(RawDoubleCoords,RawDoubleCoords))
   (signedTarget_puncture s hs) = -LinearMap.id := by
 rw [signedTarget_relative_action,sign_neg neg]
 simp

theorem signedTarget_chart_readback {X:Type} [TopologicalSpace X]
 (e:OpenPartialHomeomorph X RawDoubleCoords) (s:ℝ) (hs:s^2=1) (p:X) :
 signedNativePointChart e s hs p=actualPointOrientationCorrectionIso s hs (e p) := rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1013
