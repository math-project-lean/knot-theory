import KnotHolonomy.ContractRevision20261029.ActualTensorElectricSpatialJet

/-! The original rank-one perturbation core and its literal spatial
restriction have the SAME boundary covariant first derivative.  This is
the rank-one connection needed for the original perturbation's maximal
Hessian graph; no new spatial field or differentiability of a weak limit
is introduced. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualTensorSpatialOneFormJet
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndFields NativeProductEndInverse
open NativeProductEndSmoothOneForm NativeProductEndAdjointFrame NativeProductEndCartan
open NativeProductEndElectricForm NativeProductEndHilbertConnection NativeProductEndHilbertSpatial
open NativeEndParameterGeometry NativeEndTranslation NativeProductEndTangentBasis PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.ActualProductEndTimeField
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261021.ActualProductEndTemporalJet
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMixedReadout
open ActualEndTensorReadout ActualEndTensorTemporalJet ActualTensorElectricSlice
open ActualProductEndSpatialConnection ActualProductEndSpatialSplitting ActualBoundaryConeMetric

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem actualTensorSpatialSlice_apply
    (T : CovariantTensor S.bundle 1) (side : Bool) (t : Completion.PositiveTime)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (X : TangentSpace (𝓡 3) x) :
    let hp := (nativeOpenEnd_offAxis_iff S.completion side (x.val,t)).mpr x.property
    nativeProductEndSpatialOneForm S.completion S.bundle T side t x X =
      nativeProductEndHilbertFrame S.bundle side (x.val,t) hp
        (T (nativeProductEndSlicePoint S.completion side t x)
          (fun _ => nativeProductEndSpatialLift (G := S.completion) side (x.val,t) hp X)) := by
  dsimp only
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (x.val,t)).mpr x.property
  let q := nativeProductEndSlicePoint S.completion side t x
  let L := nativeProductEndSpatialLift (G := S.completion) side (x.val,t) hp
  change nativeProductEndHilbertFrame S.bundle side (x.val,t) hp (oneFormLinear T q (L X)) =
    nativeProductEndHilbertFrame S.bundle side (x.val,t) hp (T q (fun _ => L X))
  exact congrArg (nativeProductEndHilbertFrame S.bundle side (x.val,t) hp)
    (oneFormLinear_apply T q (L X))

theorem actualTensorSpatialSlice_frame
    (T : CovariantTensor S.bundle 1) (z0 : Circle) (side : Bool) (t : Completion.PositiveTime)
    (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (i : Fin 3) :
    nativeProductEndSpatialOneForm S.completion S.bundle T side t x
      (patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 x i) =
      actualEndTensorComponent S T z0 side ![i.succ] (x,t) := by
  rw [actualTensorSpatialSlice_apply]
  unfold actualEndTensorComponent
  dsimp only
  congr 2
  funext j
  fin_cases j
  rfl

variable (hS : S.GeometryConditions)

include hS in
set_option maxHeartbeats 400000 in
theorem actualTensorSpatial_covariant_contraction
    (T : CovariantTensor S.bundle 1)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel T)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (i j : Fin 3) (p : NativeEndProduct K side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let q := nativeProductEndPoint S.completion side p
    let e := actualParallelEndFrame S.completion nu z0 side anchor
    nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT q
      ![e i.succ q,e j.succ q] =
      S.nativeAdjoint.val (actualEndTensorContraction S T z0 side anchor ![j.succ])
        q (e i.succ q) -
      T q (fun _ => leviCivitaFormula S.metricData.metric (e j.succ) (e i.succ) q) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  let q := nativeProductEndPoint S.completion side p
  let e := actualParallelEndFrame S.completion nu z0 side anchor
  let Z : Fin 2 → VectorField (n := 4) (M := ASDGeometry.Complement S.completion) :=
    ![e i.succ,e j.succ]
  have hq : q.val ∈ actualEndOpen S.completion side := ⟨(p.1.val,p.2),rfl⟩
  have he (k : Fin 4) := (actualParallelEndFrame_contMDiffAt S.completion nu z0 side anchor
    S.metricData hS.metric k q hq).mdifferentiableAt (by simp)
  have hZ (k : Fin 2) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x,Z k x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement S.completion))) q := by
    fin_cases k
    · exact he i.succ
    · exact he j.succ
  have h := nativeCovariantTensor_on_differentiable_fields AdjointModel S.metricData.metric
    S.nativeAdjoint.val T hT Z q hZ
  rw [nativeCovariantStep_eq_action] at h
  have hhead : (fun k : Fin 2 => Z k q) = ![e i.succ q,e j.succ q] := by
    funext k
    fin_cases k <;> rfl
  have htailAll : (fun x => T x (fun k : Fin 1 => Z k.succ x)) =
      actualEndTensorContraction S T z0 side anchor ![j.succ] := by
    funext x
    congr 1
    funext k
    fin_cases k
    rfl
  have hupdate : Function.update (fun k : Fin 1 => Z k.succ q) 0
      (leviCivitaFormula S.metricData.metric (Z (Fin.succ 0)) (Z 0) q) =
      fun _ => leviCivitaFormula S.metricData.metric (e j.succ) (e i.succ) q := by
    funext k
    fin_cases k
    simp only [Function.update_self]
    rfl
  have hZzero : Z 0 q = e i.succ q := rfl
  simpa only [hhead,nativeTensorStepAction,htailAll,Fin.sum_univ_one,hupdate,hZzero] using h

include hS in
set_option maxHeartbeats 400000 in
/-- SAME rank-one core first jet in the actual boundary connection, with
the genuine original Levi-Civita correction retained. -/
theorem actualTensorSpatial_spatial_readout
    (T : CovariantTensor S.bundle 1)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel T)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (i j : Fin 3) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let Y := fun (k : Fin 3) y => patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 y k
    actualEndTensorComponent S
      (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)
      z0 side ![i.succ,j.succ] p =
      hilbertNativeAdjointConnection (𝓡 3) (S.boundary side).val (S.boundary side).property.1
        (fun y => nativeProductEndSpatialOneForm S.completion S.bundle T side p.2 y (Y j y))
        p.1 (Y i p.1) -
      nativeProductEndSpatialOneForm S.completion S.bundle T side p.2 p.1
        (leviCivitaFormula (actualBoundaryConeMetric _ (Nat.cast_ne_zero.mpr hS.metric.1.ne'))
          (Y j) (Y i) p.1) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  let q := nativeProductEndPoint S.completion side p
  let e := actualParallelEndFrame S.completion nu z0 side anchor
  let Y := fun (k : Fin 3) y => patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 y k
  let C := actualEndTensorContraction S T z0 side anchor ![j.succ]
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let H := nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
  let cov := hilbertNativeAdjointConnection (𝓡 3)
    (S.boundary side).val (S.boundary side).property.1
  let L := leviCivitaFormula
    (actualBoundaryConeMetric _ (Nat.cast_ne_zero.mpr hS.metric.1.ne')) (Y j) (Y i) p.1
  have hq : q.val ∈ actualEndOpen S.completion side := ⟨(p.1.val,p.2),rfl⟩
  have hY (k : Fin 3) := patchedConeFrame_contMDiff (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0 k
  obtain ⟨U,hU,hUC⟩ := actualEndTensorContraction_smooth_germ S hS T hT z0 side anchor
    ![j.succ] q hq
  have hC := smoothTensor_contraction_mdifferentiableAt AdjointModel T hT q
    (fun k : Fin 1 => e (![j.succ] k)) (fun k =>
      (actualParallelEndFrame_contMDiffAt S.completion nu z0 side anchor
        S.metricData hS.metric (![j.succ] k) q hq).mdifferentiableAt (by simp))
  have hcov' : S.nativeAdjoint.val U q = S.nativeAdjoint.val C q :=
    S.nativeAdjoint.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hU q).mdifferentiableAt (by simp)) hC (by simp) hUC
  have hslice : nativeProductEndHilbertSlice S.bundle side C p.2 =
      fun y => nativeProductEndSpatialOneForm S.completion S.bundle T side p.2 y (Y j y) := by
    funext y
    exact (actualEndTensorContraction_readout S T z0 side anchor ![j.succ] (y,p.2)).trans
      (actualTensorSpatialSlice_frame S T z0 side p.2 y j).symm
  have hgslice := actualHilbertSlice_germ S.bundle side p.2 p.1 U C hUC
  rw [hslice] at hgslice
  have hconn := nativeProductEndHilbertConnection_spatial S.bundle S.adjoint
    S.reference S.nativeAdjoint S.boundary hS.ends side U hU p.2 ht p.1 (Y i p.1)
  dsimp only at hconn
  rw [nativeBoundaryHilbertConnection_germ S.boundary side _ _ p.1 hgslice (Y i p.1)] at hconn
  have hei : e i.succ q =
      nativeProductEndSpatialLift (G := S.completion) side (p.1.val,p.2) hp (Y i p.1) :=
    actualParallelEndFrame_atPoint S.completion nu z0 side anchor p i.succ
  have hderiv : H (S.nativeAdjoint.val C q (e i.succ q)) =
      cov (fun y => nativeProductEndSpatialOneForm S.completion S.bundle T side p.2 y (Y j y))
        p.1 (Y i p.1) := by
    rw [← hcov',hei]
    exact hconn
  have hLC : leviCivitaFormula S.metricData.metric (e j.succ) (e i.succ) q =
      nativeProductEndSpatialLift (G := S.completion) side (p.1.val,p.2) hp L := by
    change leviCivitaFormula S.metricData.metric
      (actualBoundarySpatialLift S.completion side anchor (Y j))
      (actualBoundarySpatialLift S.completion side anchor (Y i)) q = _
    rw [actualProductEnd_spatialLC S.completion nu S.metricData hS.metric side anchor
      (Y i) (Y j) (hY i) (hY j) p ht]
    rw [nativeProductEndPoint_mfderiv,nativeProductEndSpatialLift_apply]
    rfl
  have hcorr : H (T q (fun _ =>
      leviCivitaFormula S.metricData.metric (e j.succ) (e i.succ) q)) =
      nativeProductEndSpatialOneForm S.completion S.bundle T side p.2 p.1 L := by
    rw [hLC]
    exact (actualTensorSpatialSlice_apply S T side p.2 p.1 L).symm
  have h := congrArg H (actualTensorSpatial_covariant_contraction S hS T hT z0 side anchor i j p)
  rw [map_sub,hderiv,hcorr] at h
  refine Eq.trans ?_ h
  unfold actualEndTensorComponent
  dsimp only
  congr 2
  funext k
  fin_cases k <;> exact (actualParallelEndFrame_atPoint S.completion nu z0 side anchor p _).symm

#print axioms actualTensorSpatialSlice_frame
#print axioms actualTensorSpatial_covariant_contraction
#print axioms actualTensorSpatial_spatial_readout
end KnotHolonomy.ContractRevision20261029.ActualTensorSpatialOneFormJet
end
