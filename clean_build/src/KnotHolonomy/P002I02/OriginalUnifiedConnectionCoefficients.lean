import KnotHolonomy.P002I02.OriginalRegularCoefficients
import KnotHolonomy.P002I02.OriginalNativeTangent
import KnotHolonomy.P002I02.OriginalLocalLiftSmooth

/-! The same original connection on every literal chart: the supplied
full-cover coefficient on singular charts and the constructed native
coefficient on original regular charts. Smoothness, physical readback, and
arbitrary frame-value realization are outputs on this one fixed atlas. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

def originalUnifiedReadout (i : OriginalNativeChart S) (T : ASDAdjoint.Section S.bundle) :
    Model 4 → ASDAdjoint.AdjointModel :=
  match i with
  | Sum.inl p => ASDAdjoint.localLift S.bundle (S.atlas.charts p) T
  | Sum.inr a => originalRegularReadout S a T

def originalUnifiedCoefficient (hS : S.GeometryConditions) (i : OriginalNativeChart S) :
    Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel :=
  match i with
  | Sum.inl p => originalCoverCoefficient S hS p
  | Sum.inr a => originalRegularCoefficient S a

theorem originalUnifiedCoefficient_smooth (hS : S.GeometryConditions)
    (i : OriginalNativeChart S) :
    ContDiffOn ℝ ∞ (originalUnifiedCoefficient S hS i) (originalNativeDomain S i) := by
  cases i with
  | inl p => exact originalCoverCoefficient_smooth S hS p
  | inr a => exact originalRegularCoefficient_smooth S a

theorem originalUnifiedReadout_smooth (i : OriginalNativeChart S)
    (T : ASDAdjoint.Section S.bundle) (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T) :
    ContDiffOn ℝ ∞ (originalUnifiedReadout S i T) (originalNativeOffAxisSet S i) := by
  cases i with
  | inl p => exact originalLocalLift_smooth S p T hT
  | inr a =>
      rw [originalNativeOffAxisSet_regular]
      exact originalRegularReadout_smooth S a T hT

theorem originalUnifiedReadout_eq_frame (i : OriginalNativeChart S)
    (T : ASDAdjoint.Section S.bundle) (z : OriginalNativeOffAxis S i) :
    originalUnifiedReadout S i T z.val =
      originalNativeFrame S i z (T (originalNativePoint S i z)) := by
  cases i with
  | inl p =>
      have hz : z.val ∈ ASDAdjoint.OffAxisSource (G := S.completion) nu
          (S.atlas.charts p).chart := z.property
      simp only [originalUnifiedReadout, ASDAdjoint.localLift, dite_eq_left hz]
      rfl
  | inr a =>
      let := S.adjoint.fiberBundle
      let := S.adjoint.vectorBundle
      exact (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a).continuousLinearMapAt_apply_of_mem ℝ
          (originalRegularPoint_mem_frame S a z.val z.property.1) _

theorem originalUnifiedCoefficient_readback (hS : S.GeometryConditions)
    (i : OriginalNativeChart S) (T : ASDAdjoint.Section S.bundle)
    (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T)
    (z : OriginalNativeOffAxis S i) (v : Model 4) :
    fderiv ℝ (originalUnifiedReadout S i T) z.val v +
      originalUnifiedCoefficient S hS i z.val v (originalUnifiedReadout S i T z.val) =
      originalNativeFrame S i z
        (S.nativeAdjoint.val T (originalNativePoint S i z) (originalNativeTangent S i z v)) := by
  cases i with
  | inl p =>
      have h := originalCoverDerivativeReadout_eq_native S hS p T hT ⟨z.val, z.property⟩ v
      rw [originalCoverDerivativeReadout,
        fderivWithin_of_isOpen (S.atlas.charts p).offAxis_open z.property] at h
      exact h
  | inr a =>
      let := S.completion.ambientCharts
      let := S.completion.ambientManifold
      let := S.adjoint.fiberBundle
      let := S.adjoint.vectorBundle
      let := S.adjoint.smoothBundle
      rw [show fderiv ℝ (originalUnifiedReadout S (Sum.inr a) T) z.val v +
          originalUnifiedCoefficient S hS (Sum.inr a) z.val v
            (originalUnifiedReadout S (Sum.inr a) T z.val) =
          originalRegularNativeDerivativeReadout S a T z.val v from
        originalRegularCoefficient_readback S a T hT z.val z.property.1 v]
      exact (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a).continuousLinearMapAt_apply_of_mem ℝ
          (originalRegularPoint_mem_frame S a z.val z.property.1) _

/-- Any actual frame value is realized by an original global smooth section.
This supplies coefficient transformation proofs without a new test-section
surjectivity premise. -/
theorem exists_originalUnifiedReadout_value (i : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) (a : ASDAdjoint.AdjointModel) :
    ∃ T : ASDAdjoint.Section S.bundle,
      ASDAdjoint.SmoothSection S.bundle S.adjoint T ∧
        originalUnifiedReadout S i T z.val = a := by
  obtain ⟨T, hT, hv⟩ := exists_originalSmoothSection_value S (originalNativePoint S i z)
    ((originalNativeFrame S i z).symm a)
  refine ⟨T, hT, ?_⟩
  rw [originalUnifiedReadout_eq_frame, hv]
  exact (originalNativeFrame S i z).apply_symm_apply a

#print axioms originalUnifiedReadout
#print axioms originalUnifiedCoefficient
#print axioms originalUnifiedCoefficient_smooth
#print axioms originalUnifiedReadout_smooth
#print axioms originalUnifiedReadout_eq_frame
#print axioms originalUnifiedCoefficient_readback
#print axioms exists_originalUnifiedReadout_value

end KnotHolonomy.P002I02
