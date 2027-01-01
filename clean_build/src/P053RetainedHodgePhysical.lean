import P053RetainedHodgeData

/-! The actual full retained Hodge producer. Singular charts keep the
historical full-cover matrix, including the axis. Regular charts use the
literal original metric and the sign of the original ambient top form.
No chart-orientation agreement or new Hodge premise is supplied. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped ContDiff Topology BigOperators Matrix Manifold
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets P026Hodge
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261114.IntrinsicHodgeCoefficients067
open KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry

namespace P053.RetainedHodge
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)

local instance physicalColourNorm : NormedAddCommGroup AdjointModel := inferInstance
local instance physicalColourInner : InnerProductSpace ℝ AdjointModel := inferInstance
local instance physicalColourSpace : NormedSpace ℝ AdjointModel :=
  (inferInstance : InnerProductSpace ℝ AdjointModel).toNormedSpace

local instance physicalFormNorm : NormedAddCommGroup (P053CalibratedHodge.FourForm AdjointModel) :=
  ContinuousAlternatingMap.instNormedAddCommGroup
local instance physicalFormSeminorm : SeminormedAddCommGroup (P053CalibratedHodge.FourForm AdjointModel) :=
  physicalFormNorm.toSeminormedAddCommGroup
local instance : NormedSpace ℝ (P053CalibratedHodge.FourForm AdjointModel) :=
  ContinuousAlternatingMap.instNormedSpace
local instance : NormedSpace ℝ (P053CalibratedHodge.FourForm AdjointModel →L[ℝ]
    P053CalibratedHodge.FourForm AdjointModel) := ContinuousLinearMap.toNormedSpace


open KnotHolonomy.ContractRevision20261109.SourceOrientedHodgeModel
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates

/-- The regular branch is exactly the original physical Hodge pulled back
by both original tangent slots; its sign is the original ambient top form. -/
theorem regular_physical_pullback (a : Complement S.completion)
    (z : OriginalNativeOffAxis S (.inr a))
    (T : TangentSpace (𝓡 4) (originalNativePoint S (.inr a) z)
      [⋀^Fin 2]→L[ℝ] AdjointModel) :
    (hodgeTwo S hS).star (.inr a) z.val
      (T.compContinuousLinearMap (originalNativeTangent S (.inr a) z)) =
      (hodgeAt S.completion S.metricData.metric (originalNativePoint S (.inr a) z) T).compContinuousLinearMap (originalNativeTangent S (.inr a) z) := by
  let D : NativeE 4 ≃L[ℝ] TangentSpace (𝓡 4) (originalNativePoint S (.inr a) z) :=
    (LinearEquiv.ofBijective (originalNativeTangent S (.inr a) z).toLinearMap
      ⟨originalNativeTangent_injective S hS (.inr a) z,
        originalNativeTangent_surjective S hS (.inr a) z⟩).toContinuousLinearEquiv
  have hD : D.toContinuousLinearMap = originalNativeTangent S (.inr a) z := rfl
  have hm : ∀ v w, (((originalNativeMetric S hS).tensor (.inr a) z.val).toBilinForm) v w =
      actualMetricBilinear S.metricData.metric (originalNativePoint S (.inr a) z) (D v) (D w) :=
    originalNativeMetricTensor_eq_original S hS (.inr a) z
  have ho : 0 < originalNativeOrientationForm S (.inr a) z P053CalibratedHodge.e4 ↔
      0 < orientationForm S.completion (originalNativePoint S (.inr a) z)
        (P053CalibratedHodge.e4.map D.toLinearEquiv) := Iff.rfl
  have h := orientedHodge_pullback P053CalibratedHodge.e4 D
    (ContinuousLinearMap.id ℝ AdjointModel)
    (((originalNativeMetric S hS).tensor (.inr a) z.val).toBilinForm)
    (actualMetricBilinear S.metricData.metric (originalNativePoint S (.inr a) z))
    (originalNativeOrientationForm S (.inr a) z)
    (orientationForm S.completion (originalNativePoint S (.inr a) z)) hm ho T
  rw [← original_hodgeAt_eq_orientedHodge] at h
  rw [hodgeTwo_regular,P037Hodge.calibratedHodge_is_orientedHodge
    P053CalibratedHodge.e4 ((originalNativeMetric S hS).tensor (.inr a) z.val)
    (originalNativeOrientationForm S (.inr a) z) (regularSign S a z.val)
    (regularSign_original S a z)]
  change orientedHodge P053CalibratedHodge.e4
    (((originalNativeMetric S hS).tensor (.inr a) z.val).toBilinForm)
    (originalNativeOrientationForm S (.inr a) z)
    (T.compContinuousLinearMap D.toContinuousLinearMap) =
    (hodgeAt S.completion S.metricData.metric (originalNativePoint S (.inr a) z) T).compContinuousLinearMap D.toContinuousLinearMap
  exact h

/-- The same original physical Hodge readback for both full chart kinds. -/
theorem physical_pullback (i : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i)
    (T : TangentSpace (𝓡 4) (originalNativePoint S i z) [⋀^Fin 2]→L[ℝ] AdjointModel) :
    (hodgeTwo S hS).star i z.val (T.compContinuousLinearMap (originalNativeTangent S i z)) =
      (hodgeAt S.completion S.metricData.metric (originalNativePoint S i z) T).compContinuousLinearMap (originalNativeTangent S i z) := by
  cases i with
  | inl p => exact RetainedMetricStar.singularStar_physical_pullback S hS p ⟨z.val,z.property⟩ T
  | inr a => exact regular_physical_pullback S hS a z T

#print axioms regular_physical_pullback
#print axioms physical_pullback
end P053.RetainedHodge
