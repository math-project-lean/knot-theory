import KnotHolonomy.ContractRevision20261030.ActualVariationSliceBounds
import KnotHolonomy.ContractRevision20261029.ActualTensorSpatialOneFormHessian
import KnotHolonomy.ContractRevision20261029.ActualEndTestTransposeFirstJet
import KnotHolonomy.ContractRevision20261029.ActualWeakCurvatureTimeDerivative
import KnotHolonomy.ContractRevision20261029.ProductL2SliceConvergence
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

set_option maxHeartbeats 8000000

/-! The original core variation, including its time component, belongs
to the original closed boundary graph on almost every original time slice.
Only the missing scalar-input derivative is added to the already proved
spatial divergence/curl dictionary. All entries come from the SAME first
covariant derivative core. No maximal-domain or graph-membership premise
is introduced. SOURCE_ONLY until a matching kernel-on receipt exists.

This is a boundary-domain bridge for the original variation; the actual
weighted four-dimensional time equation and Fredholm conclusion are not
claimed here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped ContDiff Manifold BigOperators ENNReal Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualVariationNativeGraph
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis GaugeGeometry SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFirstJetCurvature NativeEndParameterGeometry PositiveWeightSupply
open NativeProductEndSmoothOneForm NativeFredholm NativeProductEndAdjointFrame
open NativeProductEndTangentBasis NativeProductEndHilbertConnection NativeProductEndHilbertSpatial
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CoreDerivative
open KnotHolonomy.ContractRevision20261021.ActualProductEndTemporalJet
open KnotHolonomy.ContractRevision20261021.ActualProductEndMixedReadout
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029
open ActualEndTensorReadout ActualTensorSpatialOneFormHessian
open ActualEndTestTransposeFirstJet ActualProductEndTimeComponent
open ActualWeakCurvatureTimeDerivative ProductL2SliceConvergence ActualWeakEndBandTime
open KnotHolonomy.ContractRevision20261030
open ActualVariationSliceBounds NativeBoundedSmoothMinimal

private theorem smoothNativeField_coordinate_succ (K : Representative) (nu : ℝ)
    (z0 : Circle) (u : SmoothExtended K) (x : Complement K) (i : Fin 3) :
    fieldCoordinates K nu z0 (smoothNativeField K u) x i.succ =
      u.2 x (patchedConeFrame K nu z0 x i) := by
  fin_cases i <;> rfl

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
/-- The missing time-component spatial derivative is the same (i,0)
first-jet entry. It follows by cancelling the SAME time derivative in the
already proved mixed Cartan and temporal-jet identities. -/
theorem actualTimeComponent_nativeD0
    (T : CovariantTensor S.bundle 1)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel T)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) (i : Fin 3) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let cov := hilbertNativeAdjointConnection (𝓡 3)
      (S.boundary side).val (S.boundary side).property.1
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3)
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
    nativeSmoothD0 cov hcov
      (actualProductEndTimeSmoothSection S.bundle S.adjoint side anchor T hT p.2) p.1
      (patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 p.1 i) =
    actualEndTensorComponent S
      (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)
      z0 side ![i.succ,0] p := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let Y := fun x => patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 x i
  have hY := patchedConeFrame_contMDiff (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0 i
  have hm := actualProductEndFirstJet_mixed_readout S.bundle S.adjoint S.metricData.metric
    S.reference S.nativeAdjoint S.boundary hS.ends side anchor T hT p.2 ht p.1 Y hY
  have htj := actualProductEndFirstJet_time_spatial_readout S.bundle S.adjoint nu
    S.metricData hS.metric S.reference S.nativeAdjoint S.boundary hS.ends
    z0 side anchor T hT p.2 ht p.1 i
  dsimp only at hm htj ⊢
  rw [map_sub,← htj] at hm
  simp only [NativeProductEndElectricForm.nativeProductEndSpatialLift_apply] at hm
  rw [actualFirstJetTensor_eq_nativeCovariantTensor AdjointModel S.metricData.metric
    S.nativeAdjoint.val KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis T hT] at hm
  let D := nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT
  let hp := (NativeEndTranslation.nativeOpenEnd_offAxis_iff S.completion side
    (p.1.val,p.2)).mpr p.1.property
  let q := nativeProductEndPoint S.completion side p
  let e := actualProductEndFrame S.completion nu z0 side (p.1.val,p.2) hp
  let H := nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
  have hr (j k : Fin 4) : actualEndTensorComponent S D z0 side ![j,k] p =
      H (D q ![e j,e k]) := by
    change H (D q (fun l => e (![j,k] l))) = H (D q ![e j,e k])
    apply congrArg H
    apply congrArg (D q)
    funext l
    fin_cases l <;> rfl
  change H (D q ![e 0,e i.succ]) - H (D q ![e i.succ,e 0]) =
    H (D q ![e 0,e i.succ]) - _ at hm
  simp only [← hr] at hm
  let cov := hilbertNativeAdjointConnection (𝓡 3)
    (S.boundary side).val (S.boundary side).property.1
  change actualEndTensorComponent S D z0 side ![0,i.succ] p -
      actualEndTensorComponent S D z0 side ![i.succ,0] p =
    actualEndTensorComponent S D z0 side ![0,i.succ] p -
      cov (actualProductEndTimeSmoothSection S.bundle S.adjoint side anchor T hT p.2)
        p.1 (Y p.1) at hm
  simp only [sub_eq_add_neg] at hm
  exact (neg_injective (add_left_cancel hm)).symm

/-- Literal readout of the first derivative of this original core. -/
def actualVariationJetReadout (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (z0 : Circle) (side : Bool) (i j : Fin 4) :
    NativeEndProduct K side → HilbertSU2 :=
  actualEndTensorComponent S (originalCoreCovariantDerivative S hS 1 k b).val.val
    z0 side ![i,j]

/-- Four outputs of the original boundary Hessian; the scalar output
and the derivative of the original time input are both retained. -/
def actualVariationHessianReadout (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) : RealForm :=
  let D := actualVariationJetReadout S hS k b z0 side
  WithLp.toLp 2 (Fin.cases (∑ i : Fin 3, D i.succ i.succ p)
    (fun i => -((if side then (1 : ℝ) else -1) • D i.succ 0 p) +
      (D (coneHodgeFirst i).succ (coneHodgeSecond i).succ p -
        D (coneHodgeSecond i).succ (coneHodgeFirst i).succ p)))

include hS in
/-- Equality with the literal native Hessian, before any Lp packaging. -/
theorem actualVariationHessianReadout_eq_native (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    fieldCoordinates (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
      (smoothNativeField _
        (nativeConeExtendedHessian (ASDGeometry.endKnot (K := K) side)
          (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
          (actualCoreVariationSmoothSlice S (k+1) b (if side then 1 else -1) side anchor p.2)))
      p.1 = actualVariationHessianReadout S hS k b z0 side p := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  apply PiLp.ext
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact actualTensorSpatial_nativeHessian_scalar S hS b.val.val b.val.property.1
      z0 side anchor p ht
  · rw [smoothNativeField_coordinate_succ]
    let cov := hilbertNativeAdjointConnection (𝓡 3)
      (S.boundary side).val (S.boundary side).property.1
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3)
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
    let alpha := nativeProductEndSpatialSmoothOneForm S.completion S.bundle S.adjoint
      b.val.val b.val.property.1 side p.2
    let psi := actualProductEndTimeSmoothSection S.bundle S.adjoint side anchor
      b.val.val b.val.property.1 p.2
    let v := patchedConeFrame (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 p.1 i
    let D := actualVariationJetReadout S hS k b z0 side
    have hcurl := actualTensorSpatial_nativeHessian_oneForm S hS
      b.val.val b.val.property.1 z0 side anchor p ht i
    change -(nativeSmoothD0 cov hcov
        (0 : ConeSmoothSection (ASDGeometry.endKnot (K := K) side) HilbertSU2) p.1 v) +
      nativeSmoothHodgeD1 (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0 cov hcov alpha p.1 v =
        D (coneHodgeFirst i).succ (coneHodgeSecond i).succ p -
          D (coneHodgeSecond i).succ (coneHodgeFirst i).succ p at hcurl
    rw [map_zero] at hcurl
    change -(0 : HilbertSU2) + _ = _ at hcurl
    rw [neg_zero,zero_add] at hcurl
    have hgrad := actualTimeComponent_nativeD0 S hS b.val.val b.val.property.1
      z0 side anchor p ht i
    change nativeSmoothD0 cov hcov psi p.1 v = D i.succ 0 p at hgrad
    change -(nativeSmoothD0 cov hcov ((if side then (1 : ℝ) else -1) • psi) p.1 v) +
      nativeSmoothHodgeD1 (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0 cov hcov alpha p.1 v =
      -((if side then (1 : ℝ) else -1) • D i.succ 0 p) +
        (D (coneHodgeFirst i).succ (coneHodgeSecond i).succ p -
          D (coneHodgeSecond i).succ (coneHodgeFirst i).succ p)
    rw [map_smul]
    change -((if side then (1 : ℝ) else -1) • nativeSmoothD0 cov hcov psi p.1 v) + _ = _
    rw [hgrad,hcurl]

include hS in
theorem actualVariationHessianReadout_memLp_two (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (z0 : Circle) (side : Bool) :
    MemLp (actualVariationHessianReadout S hS k b z0 side) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  have hD (i j : Fin 4) : MemLp (actualVariationJetReadout S hS k b z0 side i j) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) :=
    originalCore_endTensorComponent_memLp_two S hS 2 k
      (originalCoreCovariantDerivative S hS 1 k b) z0 side ![i,j]
  apply memLp_piLp_iff.mpr
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · change MemLp (fun p => ∑ i : Fin 3, actualVariationJetReadout S hS k b z0 side i.succ i.succ p)
      2 (nativeProductEndTailMeasure K (nu : ℝ) side)
    exact memLp_finsetSum Finset.univ (fun i _ => hD i.succ i.succ)
  · exact ((hD i.succ 0).const_smul (if side then (1 : ℝ) else -1)).neg.add
      ((hD (coneHodgeFirst i).succ (coneHodgeSecond i).succ).sub
        (hD (coneHodgeSecond i).succ (coneHodgeFirst i).succ))

include hS in
/-- All domain inputs are derived for this same original core variation.
This is the original minimal graph, including its scalar/time component. -/
theorem actualCoreVariation_native_minimal_ae (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side) :
    ∀ᵐ t ∂nativeEndTailTimeMeasure, 1 < t.val ∧
      ∃ hvalue : NativeMemL2 (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
        (smoothNativeField _ (actualCoreVariationSmoothSlice S (k+1) b
          (if side then 1 else -1) side anchor t)),
      ∃ houtput : MemLp (fun x => actualVariationHessianReadout S hS k b z0 side (x,t)) 2
        (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)),
      (toH (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
        (smoothNativeField _ (actualCoreVariationSmoothSlice S (k+1) b
          (if side then 1 else -1) side anchor t)) hvalue,
        houtput.toLp (fun x => actualVariationHessianReadout S hS k b z0 side (x,t))) ∈
      (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_pos.mpr hS.metric.1) z0
        (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2).graph := by
  have hslice := product_memLp_two_slices
    (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) nativeEndTailTimeMeasure
    (actualVariationHessianReadout_memLp_two S hS k b z0 side)
  filter_upwards [nativeEndTailTime_gt_one,hslice] with t ht houtput
  have hsign : (if side then (1 : ℝ) else -1) * (if side then 1 else -1) = 1 := by
    cases side <;> norm_num
  have hvalue := actualCoreVariationSlice_memL2 S hS (k+1) b
    (if side then 1 else -1) hsign z0 side anchor t ht
  let u := actualCoreVariationSmoothSlice S (k+1) b (if side then 1 else -1) side anchor t
  let B := nativeConeExtendedHessian (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
  have heq : fieldCoordinates (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
      (smoothNativeField _ (B u)) =
    (fun x => actualVariationHessianReadout S hS k b z0 side (x,t)) := by
    funext x
    exact actualVariationHessianReadout_eq_native S hS k b z0 side anchor (x,t) ht
  have hout : NativeMemL2 (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
      (smoothNativeField _ (B u)) := by
    change MemLp _ 2 _
    rw [heq]
    exact houtput
  obtain ⟨C,hC,hbound⟩ := actualCoreVariationSlice_coefficient_bound S hS (k+1) b
    (if side then 1 else -1) hsign z0 side anchor t ht
  have hg := nativeBoundedSmooth_mem_minimal_graph (ASDGeometry.endKnot (K := K) side)
    nu hS.metric.1 z0 (S.boundary side).val (S.boundary side).property.1
    (S.boundary side).property.2 u C hC hbound hvalue hout
  have heLp : toH (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
      (smoothNativeField _ (B u)) hout =
    houtput.toLp (fun x => actualVariationHessianReadout S hS k b z0 side (x,t)) := by
    apply Lp.ext
    filter_upwards [hout.coeFn_toLp,houtput.coeFn_toLp] with x hx hy
    exact hx.trans ((congrFun heq x).trans hy.symm)
  rw [heLp] at hg
  exact ⟨ht,hvalue,houtput,hg⟩

#print axioms actualTimeComponent_nativeD0
#print axioms actualVariationHessianReadout_eq_native
#print axioms actualVariationHessianReadout_memLp_two
#print axioms actualCoreVariation_native_minimal_ae
end KnotHolonomy.ContractRevision20261030.ActualVariationNativeGraph
end
