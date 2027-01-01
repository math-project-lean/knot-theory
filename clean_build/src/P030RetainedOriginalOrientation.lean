import P030PH01RetainedSignedDensity
import P030ExactSelectedHodgeLaws
import P030ExactSelectedCapSigns

/-! The retained normalized chart reads the original complete native metric,
and its positive orientation is proved from the unchanged original ambient
top form.  The regular comparison uses the genuine cover tangent map. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open P026OriginalContext P026Hodge GG28Construction P030Original
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates
open NativeNormalFullCoverOrientation NativeEuclideanMetricTensor NativeNormalCoverLeviCivita
open ASDNormalConventions ASDCharacteristicNumbers

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hn : 0 < n) (anchor : Circle)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (Q : C0 x d n S hn anchor)

/-- Both slots of the unchanged D8 metric are the original full native
cover metric. This statement includes every axis point. -/
theorem retainedOriginalFullMetric
    (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (z v w : E4) :
    let L := retained950NativeGauge (retained984Weight x d n S p a.val)
    Q.D8.metric.tensor i z v w =
      actualEuclideanMetricTensor (actualAtlasCoverSmoothMetric S hS p)
        (L.symm z) (L.symm v) (L.symm w) :=
  P026SelectedDerivative.retained_metric_read x d S hS hn Q.g Q.D7 Q.D8 i p a hi z v w

private theorem fourForm_linear_change
    (A : E4 [⋀^Fin 4]→L[ℝ] ℝ) (L : E4 ≃L[ℝ] E4) :
    A (fun j => L (EuclideanSpace.basisFun (Fin 4) ℝ j)) =
      A (EuclideanSpace.basisFun (Fin 4) ℝ) * L.toLinearMap.det := by
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have he := congrArg
    (fun B : E4 [⋀^Fin 4]→ₗ[ℝ] ℝ => B (fun j => L (e j)))
    (AlternatingMap.eq_smul_basis_det e A.toAlternatingMap)
  change A (fun j => L (e j)) = A e * e.det (fun j => L (e j)) at he
  have hd : e.det (fun j => L (e j)) = L.toLinearMap.det := by
    change e.det (L.toLinearMap ∘ e) = _
    rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  rw [hd] at he
  exact he

/-- Original ambient orientation evaluated on the actual cover tangent and
the actual retained 950 gauge. The positive degree n is kept explicitly. -/
theorem retainedOriginalPhysicalOrientationCoefficient
    (p : Completion.Surface d.disk) (a : retained949Domain x d n S p)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart) :
    orientationForm S.completion (coverPoint n (S.atlas.charts p).chart z)
      (retainedOriginalPhysicalBasis x d n S hS p a z) =
      (axis953Sign (retained984Weight x d n S p a.val) *
        retained984Weight x d n S p z.val) * (n : ℝ) := by
  let L := retained950NativeGauge (retained984Weight x d n S p a.val)
  let A := (orientationForm S.completion (coverPoint n (S.atlas.charts p).chart z)).compContinuousLinearMap
    (coverTangent n (S.atlas.charts p).chart z)
  have hA := fourForm_linear_change A L.symm
  have hraw : A (EuclideanSpace.basisFun (Fin 4) ℝ) =
      retained984Weight x d n S p z.val * (n : ℝ) := by
    have hc := actualCoverOrientationCoefficient_eq S.completion n (S.atlas.charts p).chart z
    exact hc
  change A (fun j => L.symm (EuclideanSpace.basisFun (Fin 4) ℝ j)) = _
  rw [hA, hraw, gauge1097_symm_det]
  ring

/-- The selected retained sign is exactly the positive sign of the original
physical top form on the true transported basis, with no orientation input. -/
theorem retainedOriginalPhysicalOrientation_positive
    (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (hz : retained950NativeGauge (retained984Weight x d n S p a.val) z.val ∈ Q.D7.native.domain i) :
    0 < orientationForm S.completion (coverPoint n (S.atlas.charts p).chart z)
      (retainedOriginalPhysicalBasis x d n S hS p a z) := by
  let L := retained950NativeGauge (retained984Weight x d n S p a.val)
  have hp := selectedRetainedNormalCalibratedScalar x d n S hn Q i p a hi (L z.val) hz
  dsimp only at hp
  rw [L.symm_apply_apply] at hp
  rw [retainedOriginalPhysicalOrientationCoefficient]
  exact mul_pos hp (by exact_mod_cast hn)

theorem retainedOriginalPhysicalOrientationSign
    (i : Q.D7.native.Chart) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p)
    (hi : Q.D7.charts.finite.index i = .inr (.inr (.inl ⟨p,a⟩)))
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (hz : retained950NativeGauge (retained984Weight x d n S p a.val) z.val ∈ Q.D7.native.domain i) :
    nativeScalarOrientationSign
      (orientationForm S.completion (coverPoint n (S.atlas.charts p).chart z)
        (retainedOriginalPhysicalBasis x d n S hS p a z)) = 1 := by
  exact if_pos (retainedOriginalPhysicalOrientation_positive x d n S hS hn anchor Q i p a hi z hz)

#print axioms retainedOriginalFullMetric
#print axioms retainedOriginalPhysicalOrientationCoefficient
#print axioms retainedOriginalPhysicalOrientation_positive
#print axioms retainedOriginalPhysicalOrientationSign
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
