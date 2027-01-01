import KnotHolonomy.ContractRevision20261029.ActualTensorSpatialOneFormJet
import KnotHolonomy.ContractRevision20261029.ActualTensorElectricScalar

/-! The literal divergence and curl of the SAME spatial restriction of an
original rank-one perturbation core. These are BOTH outputs of the original
native Hessian; the true scalar output is retained. The Levi-Civita terms
cancel in the curl by the original metric torsion identity. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualTensorSpatialOneFormHessian
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndSmoothOneForm NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualProductEndTimeField
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open ActualEndTensorReadout ActualTensorElectricSlice ActualTensorSpatialOneFormJet
open ActualBoundaryConeMetric ActualTensorElectricScalar

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
set_option maxHeartbeats 400000 in
/-- Original native D1 of the spatial one-form slice equals the antisymmetrized
spatial part of the literal covariant derivative of the SAME rank-one core. -/
theorem actualTensorSpatial_nativeD1
    (T : CovariantTensor S.bundle 1)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel T)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (i j : Fin 3) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let Y := fun (k : Fin 3) y => patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 y k
    let cov := hilbertNativeAdjointConnection (𝓡 3) (S.boundary side).val (S.boundary side).property.1
    nativeSmoothD1 cov (nativeProductEndSpatialSmoothOneForm S.completion S.bundle S.adjoint T hT side p.2) p.1
      (Y i p.1) (Y j p.1) =
      actualEndTensorComponent S
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)
        z0 side ![i.succ,j.succ] p -
      actualEndTensorComponent S
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)
        z0 side ![j.succ,i.succ] p := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  let Y := fun (k : Fin 3) y => patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 y k
  let cov := hilbertNativeAdjointConnection (𝓡 3) (S.boundary side).val (S.boundary side).property.1
  let alpha := nativeProductEndSpatialSmoothOneForm S.completion S.bundle S.adjoint T hT side p.2
  let g := actualBoundaryConeMetric (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_ne_zero.mpr hS.metric.1.ne')
  have hY (k : Fin 3) := (patchedConeFrame_contMDiff (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0 k p.1).mdifferentiableAt (by simp)
  have hD := nativeCovariantExteriorDerivative_apply cov alpha
    ((nativeSmoothOneForm_evaluation_contMDiff alpha).mdifferentiable (by simp))
    (hY i) (hY j)
  change nativeSmoothD1 cov alpha p.1 (Y i p.1) (Y j p.1) = _ at hD
  have htorsion := nativeLeviCivita_torsion g (Y i) (Y j) p.1
  have hLC := congrArg (alpha p.1) htorsion
  rw [map_sub] at hLC
  rw [actualTensorSpatial_spatial_readout S hS T hT z0 side anchor i j p ht,
    actualTensorSpatial_spatial_readout S hS T hT z0 side anchor j i p ht]
  rw [hD,← hLC]
  change cov (fun y => alpha y (Y j y)) p.1 (Y i p.1) -
      cov (fun y => alpha y (Y i y)) p.1 (Y j p.1) -
      (alpha p.1 (leviCivitaFormula g (Y j) (Y i) p.1) -
        alpha p.1 (leviCivitaFormula g (Y i) (Y j) p.1)) =
    (cov (fun y => alpha y (Y j y)) p.1 (Y i p.1) -
      alpha p.1 (leviCivitaFormula g (Y j) (Y i) p.1)) -
    (cov (fun y => alpha y (Y i y)) p.1 (Y j p.1) -
      alpha p.1 (leviCivitaFormula g (Y i) (Y j) p.1))
  abel

include hS in
set_option maxHeartbeats 400000 in
/-- The one-form component of the ORIGINAL native Hessian applied to
(0,a_spatial) is the cyclic spatial derivative of the SAME rank-one core.
Only this component is selected; the scalar component is not set to zero. -/
theorem actualTensorSpatial_nativeHessian_oneForm
    (T : CovariantTensor S.bundle 1)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel T)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) (i : Fin 3) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    (nativeConeExtendedHessian (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
      (0,nativeProductEndSpatialSmoothOneForm S.completion S.bundle S.adjoint T hT side p.2)).2 p.1
      (patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 p.1 i) =
      actualEndTensorComponent S
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)
        z0 side ![(coneHodgeFirst i).succ,(coneHodgeSecond i).succ] p -
      actualEndTensorComponent S
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)
        z0 side ![(coneHodgeSecond i).succ,(coneHodgeFirst i).succ] p := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let cov := hilbertNativeAdjointConnection (𝓡 3) (S.boundary side).val (S.boundary side).property.1
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3)
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
  let alpha := nativeProductEndSpatialSmoothOneForm S.completion S.bundle S.adjoint T hT side p.2
  let v := patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 p.1 i
  change -(nativeSmoothD0 cov hcov
      (0 : ConeSmoothSection (ASDGeometry.endKnot (K := K) side) SU2HilbertTrace.HilbertSU2) p.1 v) +
    nativeSmoothHodgeD1 (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0 cov hcov alpha p.1 v = _
  rw [map_zero]
  change -(0 : SU2HilbertTrace.HilbertSU2) + _ = _
  rw [neg_zero,zero_add]
  rw [nativeSmoothHodgeD1_apply,patchedConeHodgeTwo_frame _ (Nat.cast_ne_zero.mpr hS.metric.1.ne')]
  exact actualTensorSpatial_nativeD1 S hS T hT z0 side anchor
    (coneHodgeFirst i) (coneHodgeSecond i) p ht

include hS in
set_option maxHeartbeats 400000 in
/-- The full scalar output of the original Hessian on the SAME spatial one-form
slice is the actual sum of spatial one-form first-jet components. -/
theorem actualTensorSpatial_nativeHessian_scalar
    (T : CovariantTensor S.bundle 1)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel T)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    (nativeConeExtendedHessian (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
      (0,nativeProductEndSpatialSmoothOneForm S.completion S.bundle S.adjoint T hT side p.2)).1 p.1 =
      ∑ i : Fin 3, actualEndTensorComponent S
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)
        z0 side ![i.succ,i.succ] p := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  change coneSmoothCoordinateDivergence (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0
    (hilbertNativeAdjointConnection (𝓡 3) (S.boundary side).val (S.boundary side).property.1)
    (hilbertNativeAdjointConnection_contMDiff (𝓡 3) (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2)
    (nativeProductEndSpatialSmoothOneForm S.completion S.bundle S.adjoint T hT side p.2) p.1 = _
  rw [boundaryCoordinateDivergence_frame]
  apply Finset.sum_congr rfl
  intro i _
  exact (actualTensorSpatial_spatial_readout S hS T hT z0 side anchor i i p ht).symm

#print axioms actualTensorSpatial_nativeHessian_scalar
#print axioms actualTensorSpatial_nativeD1
#print axioms actualTensorSpatial_nativeHessian_oneForm
end KnotHolonomy.ContractRevision20261029.ActualTensorSpatialOneFormHessian
end
