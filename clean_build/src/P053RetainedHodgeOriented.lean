import P053RetainedHodgePhysical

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

local instance orientedColourNorm : NormedAddCommGroup AdjointModel := inferInstance
local instance orientedColourInner : InnerProductSpace ℝ AdjointModel := inferInstance
local instance orientedColourSpace : NormedSpace ℝ AdjointModel :=
  (inferInstance : InnerProductSpace ℝ AdjointModel).toNormedSpace

local instance orientedFormNorm : NormedAddCommGroup (P053CalibratedHodge.FourForm AdjointModel) :=
  ContinuousAlternatingMap.instNormedAddCommGroup
local instance orientedFormSeminorm : SeminormedAddCommGroup (P053CalibratedHodge.FourForm AdjointModel) :=
  orientedFormNorm.toSeminormedAddCommGroup
local instance : NormedSpace ℝ (P053CalibratedHodge.FourForm AdjointModel) :=
  ContinuousAlternatingMap.instNormedSpace
local instance : NormedSpace ℝ (P053CalibratedHodge.FourForm AdjointModel →L[ℝ]
    P053CalibratedHodge.FourForm AdjointModel) := ContinuousLinearMap.toNormedSpace


open KnotHolonomy.ContractRevision20261109.SourceOrientedHodgeModel
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates

/-- The actual signed native star is the original oriented Hodge in every
basis; the metric and top form are the literal physical pullbacks. -/
theorem native_oriented (i : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i)
    (b : Module.Basis (Fin 4) ℝ (NativeE 4))
    (T : P053CalibratedHodge.FourForm AdjointModel) :
    (hodgeTwo S hS).star i z.val T =
      orientedHodge b (((originalNativeMetric S hS).tensor i z.val).toBilinForm)
        (originalNativeOrientationForm S i z) T := by
  let D : NativeE 4 ≃L[ℝ] TangentSpace (𝓡 4) (originalNativePoint S i z) :=
    (LinearEquiv.ofBijective (originalNativeTangent S i z).toLinearMap
      ⟨originalNativeTangent_injective S hS i z,
        originalNativeTangent_surjective S hS i z⟩).toContinuousLinearEquiv
  let U := T.compContinuousLinearMap D.symm.toContinuousLinearMap
  have hpull : U.compContinuousLinearMap D.toContinuousLinearMap = T := by
    apply ContinuousAlternatingMap.ext
    intro v
    change T (fun k => D.symm (D (v k))) = T v
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  have hp := physical_pullback S hS i z U
  change (hodgeTwo S hS).star i z.val (U.compContinuousLinearMap D.toContinuousLinearMap) =
    (hodgeAt S.completion S.metricData.metric (originalNativePoint S i z) U).compContinuousLinearMap
      D.toContinuousLinearMap at hp
  rw [hpull] at hp
  have hm : ∀ v w, (((originalNativeMetric S hS).tensor i z.val).toBilinForm) v w =
      actualMetricBilinear S.metricData.metric (originalNativePoint S i z) (D v) (D w) :=
    originalNativeMetricTensor_eq_original S hS i z
  have ho : 0 < originalNativeOrientationForm S i z b ↔
      0 < orientationForm S.completion (originalNativePoint S i z)
        (b.map D.toLinearEquiv) := Iff.rfl
  have h := orientedHodge_pullback b D (ContinuousLinearMap.id ℝ AdjointModel)
    (((originalNativeMetric S hS).tensor i z.val).toBilinForm)
    (actualMetricBilinear S.metricData.metric (originalNativePoint S i z))
    (originalNativeOrientationForm S i z)
    (orientationForm S.completion (originalNativePoint S i z)) hm ho U
  rw [← original_hodgeAt_eq_orientedHodge] at h
  change orientedHodge b (((originalNativeMetric S hS).tensor i z.val).toBilinForm)
    (originalNativeOrientationForm S i z) (U.compContinuousLinearMap D.toContinuousLinearMap) =
    (hodgeAt S.completion S.metricData.metric (originalNativePoint S i z) U).compContinuousLinearMap
      D.toContinuousLinearMap at h
  rw [hpull] at h
  exact hp.trans h.symm

#print axioms native_oriented
end P053.RetainedHodge
