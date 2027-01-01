import P026NativeLCLinearRead
import P026GG31Whole
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026SelectedDerivative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open GG28Construction P026Connection
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
  (hn : 0 < n)
  (gcap : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D7 : GG07Data x d n S hn) (D8 : GG08Data x d n S hn gcap D7)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

local notation "F" => selectedFibre x d n S hS hAb anchor hn D7
local notation "C" => selectedCoefficients x d S hS hAb anchor hn D7


open KnotHolonomy.ContractRevision20261020
open NativeEuclideanMetricTensor NativeNormalCoverLeviCivita NativeModelCovariantTensor
open NativeNormalCoverCovariantTensor NativeCovariantCalculus P026LC P026TensorAllSlots
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984

abbrev retainedOriginalGauge (p : Completion.Surface d.disk) (bp : retained949Domain x d n S p) :
    E4 ≃L[ℝ] E4 := (retained950NativeGauge (retained984Weight x d n S p bp.val)).symm

/-- Literal D8 retained metric readback under the unchanged 950 gauge,
with both original tangent arguments retained. -/
theorem retained_metric_read (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p)
    (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩))) (z v w : E4) :
    D8.metric.tensor i z v w =
      actualEuclideanMetricTensor (actualAtlasCoverSmoothMetric S hS p)
        (retainedOriginalGauge x d S p bp z)
        (retainedOriginalGauge x d S p bp v) (retainedOriginalGauge x d S p bp w) := by
  rw [D8.actualTensor]
  simp only [GG08Reentry1034.selected1034Tensor, hi]
  change GG08Reentry1029.retained1029Tensor x d n S p
    (retained984Weight x d n S p bp.val) z v w = _
  rw [GG08Reentry1029.retained1029Tensor_apply]
  rfl

/-- The actual selected LC term is the original retained LC in each of its
two independent tangent slots, conjugated by the true normalized gauge. -/
theorem retained_LC_read (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p)
    (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩)))
    (z : E4) (hz : z ∈ D7.native.domain i) (v w : E4) :
    retainedOriginalGauge x d S p bp (nativeLC D7.native D8.metric i z v w) =
      modelLC (actualAtlasCoverSmoothMetric S hS p) (retainedOriginalGauge x d S p bp z)
        (retainedOriginalGauge x d S p bp v) (retainedOriginalGauge x d S p bp w) :=
  nativeLC_linear_original D7.native D8.metric i z hz (actualAtlasCoverSmoothMetric S hS p)
    (retainedOriginalGauge x d S p bp)
    (Filter.Eventually.of_forall (fun y v w =>
      retained_metric_read x d S hS hn gcap D7 D8 i p bp hi y v w)) v w

theorem retained_coefficient_read (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p)
    (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩))) (z w : E4) (T : F i) :
    selectedCoordinates x d n S hS hAb anchor hn D7 i (C i z w T) =
      retainedCoefficients x d S hS p (retainedOriginalGauge x d S p bp z)
        (retainedOriginalGauge x d S p bp w)
        (selectedCoordinates x d n S hS hAb anchor hn D7 i T) := by
  rw [selectedCoefficients_read]
  simp only [selectedModelCoefficients,hi,modelCoefficients]
  exact retained809Coefficients_readback x d S hS p bp z w _

/-- Complete higher tensor readback. The actual selected operator agrees
with the original native operator under the same base differential in ALL
slots and the actual selected fibre coordinates. -/
theorem retained_ordered_read {r : ℕ} (i : D7.native.Chart) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p)
    (hi : D7.charts.finite.index i = .inr (.inr (.inl ⟨p,bp⟩)))
    (s : E4 → NativeOrdered 4 r (F i)) (t : LocalTensor r AdjointModel)
    (z : E4) (hz : z ∈ D7.native.domain i)
    (hs : DifferentiableAt ℝ s z)
    (ht : DifferentiableAt ℝ t (retainedOriginalGauge x d S p bp z))
    (hread : ∀ᶠ y in 𝓝 z, ∀ v : Fin r → E4,
      t (retainedOriginalGauge x d S p bp y) (fun j => retainedOriginalGauge x d S p bp (v j)) =
        selectedCoordinates x d n S hS hAb anchor hn D7 i (s y v))
    (v : Fin (r+1) → E4) :
    selectedCoordinates x d n S hS hAb anchor hn D7 i
      (ordered x d S hS hAb anchor hn gcap D7 D8 i s z v) =
    tensorDerivative (actualAtlasCoverSmoothMetric S hS p) (retainedCoefficients x d S hS p)
      t (retainedOriginalGauge x d S p bp z) (fun j => retainedOriginalGauge x d S p bp (v j)) := by
  let Q := retainedOriginalGauge x d S p bp
  let e := selectedCoordinates x d n S hS hAb anchor hn D7 i
  let h := actualAtlasCoverSmoothMetric S hS p
  let R := retainedCoefficients x d S hS p
  have hdf : fderiv ℝ (Q : E4 → E4) = fun _ => Q.toContinuousLinearMap :=
    funext (fun y => Q.fderiv)
  have hdQ : DifferentiableAt ℝ (fderiv ℝ (Q : E4 → E4)) z := by
    rw [hdf]
    exact differentiableAt_const _
  have hread' : ∀ᶠ y in 𝓝 z, ∀ b : Fin r → E4,
      t (Q y) (fun j => fderiv ℝ (Q : E4 → E4) y (b j)) =
        e.toContinuousLinearEquiv.toContinuousLinearMap (s y b) := by
    simpa only [hdf,ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,Q,e] using hread
  have hC : ∀ a : F i,
      e.toContinuousLinearEquiv.toContinuousLinearMap (C i z (v 0) a) =
        fderiv ℝ (fun _ : E4 => e.toContinuousLinearEquiv.toContinuousLinearMap) z (v 0) a +
          R (Q z) (fderiv ℝ (Q : E4 → E4) z (v 0)) (e.toContinuousLinearEquiv.toContinuousLinearMap a) := by
    intro a
    simp only [hdf,fderiv_const_apply,zero_apply,zero_add,ContinuousLinearEquiv.coe_coe]
    exact retained_coefficient_read x d S hS hAb anchor hn D7 i p bp hi z (v 0) a
  have hΓ : ∀ w : E4,
      fderiv ℝ (Q : E4 → E4) z (nativeLC D7.native D8.metric i z (v 0) w) =
        fderiv ℝ (fderiv ℝ (Q : E4 → E4)) z (v 0) w +
          modelLC h (Q z) (fderiv ℝ (Q : E4 → E4) z (v 0)) (fderiv ℝ (Q : E4 → E4) z w) := by
    intro w
    simp only [hdf,fderiv_const_apply,zero_apply,zero_add,ContinuousLinearEquiv.coe_coe]
    exact retained_LC_read x d S hS hn gcap D7 D8 i p bp hi z hz (v 0) w
  have hnatur := direction_natural (nativeLC D7.native D8.metric i) (modelLC h) (C i) R
    Q (fun _ => e.toContinuousLinearEquiv.toContinuousLinearMap) s t z (v 0) (Fin.tail v)
    Q.differentiableAt hdQ (differentiableAt_const _) hs ht hread' hC hΓ
  simp only [hdf,ContinuousLinearEquiv.coe_coe] at hnatur
  change derivative (modelLC h) R t (Q z) (fun j => Q (v j)) =
    e (derivative (nativeLC D7.native D8.metric i) (C i) s z v) at hnatur
  rw [modelTensor_eq_original] at hnatur
  exact hnatur.symm

#print axioms retained_metric_read
#print axioms retained_LC_read
#print axioms retained_ordered_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026SelectedDerivative
