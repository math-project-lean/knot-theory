import KnotHolonomy.ContractRevision20261030.ActualVariationWeakTime
import KnotHolonomy.ContractRevision20261029.ActualPhysicalTransposeJetMatrix

/-! The actual scalar trace and doubled electric selfdual rows of the
SAME original first tensor. The existing physical target normalization,
metric trace, orientation and Hodge identities are reused. In particular
the full original core variation supplies its own time and Hessian rows.
SOURCE_ONLY until a matching kernel-on receipt exists.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualVariationPhysicalRows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFirstJetCurvature NativeProductEndAdjointFrame
open NativeEndTranslation NativeEndParameterGeometry NativeProductEndTangentBasis
open NativeProductEndSmoothOneForm
open NativeTensorTraceLast
open NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CoreDerivative
open KnotHolonomy.ContractRevision20261021.ActualProductEndTrace
open KnotHolonomy.ContractRevision20261021.ActualProductEndTargetNormalization
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261029
open ActualEndTensorReadout ActualPhysicalEndWeakTest ActualPhysicalTransposeJetMatrix
open ActualProductEndSpatialRows ActualSeamOrientationMatching
open KnotHolonomy.ContractRevision20261030.ActualVariationWeakTime
open KnotHolonomy.ContractRevision20261030.ActualVariationNativeGraph

section FiniteRows
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

theorem actualProductPositiveJetRows_add (sigma : ℝ)
    (A B : Fin 4 → Fin 4 → W) :
    actualProductPositiveJetRows sigma (A+B) =
      actualProductPositiveJetRows sigma A + actualProductPositiveJetRows sigma B := by
  funext i
  fin_cases i <;>
    simp [actualProductPositiveJetRows,Pi.add_apply,smul_add,smul_sub] <;> abel

theorem actualProductPositiveJetRows_smul (sigma c : ℝ)
    (A : Fin 4 → Fin 4 → W) :
    actualProductPositiveJetRows sigma (c • A) =
      c • actualProductPositiveJetRows sigma A := by
  funext i
  fin_cases i <;>
    simp [actualProductPositiveJetRows,Pi.smul_apply,smul_add,smul_sub,
      smul_smul,mul_comm]
end FiniteRows

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

def actualEndTensorJetArray (T : CovariantTensor S.bundle 2)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) (i j : Fin 4) : HilbertSU2 :=
  actualEndTensorComponent S T z0 side ![i,j] p

theorem actualEndTensorJetArray_add (A B : CovariantTensor S.bundle 2)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) :
    actualEndTensorJetArray S (A+B) z0 side p =
      actualEndTensorJetArray S A z0 side p + actualEndTensorJetArray S B z0 side p := by
  funext i j
  simp only [actualEndTensorJetArray,actualEndTensorComponent,Pi.add_apply,
    ContinuousMultilinearMap.add_apply,map_add]

/-- The fixed tuple indexing is made explicit once; the underlying
tensor and original product frame remain unchanged. -/
theorem actualEndTensorJetArray_apply (T : CovariantTensor S.bundle 2)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) (i j : Fin 4) :
    let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
    let e := actualProductEndFrame S.completion nu z0 side (p.1.val,p.2) hp
    actualEndTensorJetArray S T z0 side p i j =
      nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
        (T (nativeProductEndPoint S.completion side p) ![e i,e j]) := by
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let q := ASDGeometry.endPoint S.completion side (p.1.val,p.2) hp
  let e := actualProductEndFrame S.completion nu z0 side (p.1.val,p.2) hp
  let H := nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
  change H (T q (fun l => e (![i,j] l))) = H (T q ![e i,e j])
  apply congrArg H
  apply congrArg (T q)
  funext l
  fin_cases l <;> rfl

/-- Literal original scalar and selfdual target from a rank-two tensor,
with precisely the physical scalar orientation normalization. -/
def actualEndTensorPhysicalRows (T : CovariantTensor S.bundle 2)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) : RealForm := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let q := ASDGeometry.endPoint S.completion side (p.1.val,p.2) hp
  let v := actualProductEndTargetCoordinates S.completion nu z0 side (p.1.val,p.2) hp S.bundle
    (nativeTensorTraceLast S.metricData.metric T q Fin.elim0)
    (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (nativeTensorExteriorOutput S.bundle T) q)
  exact WithLp.toLp 2 (Fin.cases ((if side then (1 : ℝ) else -1) • v 0) (fun i => v i.succ))

include hS in
/-- The previously verified trace/Hodge dictionary applies to this same
tensor even when a later zeroth-order background summand is only rough. -/
theorem actualEndTensorPhysicalRows_jet_matrix (T : CovariantTensor S.bundle 2)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualEndTensorPhysicalRows S T z0 side p =
      WithLp.toLp 2 (actualProductPositiveJetRows (if side then 1 else -1)
        (actualEndTensorJetArray S T z0 side p)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let q := ASDGeometry.endPoint S.completion side (p.1.val,p.2) hp
  let e := actualProductEndFrame S.completion nu z0 side (p.1.val,p.2) hp
  let H := nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
  let F := nativeTensorExteriorOutput S.bundle T
  have hsign := actualProductEndOrientationSign_value d S.completion nu hS.metric.1 z0 side
    (p.1.val,p.2) hp
  have htrace := actualMetricTrace_productEndFrame S.completion nu z0 side (p.1.val,p.2) hp
    S.metricData hS.metric ht (T q)
  have hr (i j : Fin 4) : actualEndTensorJetArray S T z0 side p i j = H (T q ![e i,e j]) :=
    actualEndTensorJetArray_apply S T z0 side p i j
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun r => ?_) i
  · change (if side then (1 : ℝ) else -1) •
      H (nativeTensorTraceLast S.metricData.metric T q Fin.elim0) = _
    rw [nativeTensorTraceLast_zero]
    change (if side then (1 : ℝ) else -1) • H
      (∑ i : Fin 4, ∑ j : Fin 4, (metricGram S.metricData.metric q)⁻¹ i j •
        T q ![tangentFrame q i,tangentFrame q j]) = _
    rw [actualTwoTensor_trace_eq_metricFrame,htrace,map_sum]
    change (if side then (1 : ℝ) else -1) •
      (∑ i : Fin 4, H (T q ![e i,e i])) = _
    simp only [← hr]
    simp [actualProductPositiveJetRows,Fin.sum_univ_succ,add_assoc]
  · have hs := actualProductEndSelfDual_electric_coefficient S.bundle nu S.metricData hS.metric
      F z0 side (p.1.val,p.2) hp ht r
    dsimp only at hs
    rw [hsign] at hs
    change H ((2 : ℝ) • (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q)
      ![e 0,e r.succ]) = _
    rw [hs]
    simp only [F,nativeTensorExteriorOutput,antisymmetricDerivative_apply]
    change H (T q ![e 0,e r.succ]-T q ![e r.succ,e 0]) +
      (if side then (1 : ℝ) else -1) •
        H (T q ![e (coneHodgeFirst r).succ,e (coneHodgeSecond r).succ]-
          T q ![e (coneHodgeSecond r).succ,e (coneHodgeFirst r).succ]) = _
    simp only [map_sub,← hr]
    fin_cases r <;> rfl

include hS in
theorem actualEndTensorPhysicalRows_add (A B : CovariantTensor S.bundle 2)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualEndTensorPhysicalRows S (A+B) z0 side p =
      actualEndTensorPhysicalRows S A z0 side p + actualEndTensorPhysicalRows S B z0 side p := by
  rw [actualEndTensorPhysicalRows_jet_matrix S hS (A+B) z0 side p ht,
    actualEndTensorPhysicalRows_jet_matrix S hS A z0 side p ht,
    actualEndTensorPhysicalRows_jet_matrix S hS B z0 side p ht,
    actualEndTensorJetArray_add,actualProductPositiveJetRows_add]
  rfl

theorem actualCoreVariationTimeReadout_coordinate (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) (j : Fin 4) :
    actualCoreVariationTimeReadout S hS k b z0 side p j =
      actualVariationSign side j • actualVariationJetReadout S hS k b z0 side 0 j p := by
  change actualVariationSign side j • actualEndTensorComponent S
    (originalCoreCovariantDerivative S hS 1 k b).val.val z0 side (Fin.cases 0 (fun _ => j)) p = _
  have hindex : (Fin.cases 0 (fun _ : Fin 1 => j) : Fin 2 → Fin 4) = ![0,j] := by
    funext l
    fin_cases l <;> rfl
  rw [hindex]
  rfl

include hS in
/-- Full time derivative plus the SAME original Hessian, on every
literal core point. The scalar/time input is retained, with both signs. -/
theorem actualCoreVariationPhysicalRows_eq_time_hessian (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualEndTensorPhysicalRows S (originalCoreCovariantDerivative S hS 1 k b).val.val
        z0 side p =
      actualCoreVariationTimeReadout S hS k b z0 side p +
        (if side then (1 : ℝ) else -1) • actualVariationHessianReadout S hS k b z0 side p := by
  rw [actualEndTensorPhysicalRows_jet_matrix S hS _ z0 side p ht]
  apply PiLp.ext
  intro j
  simp only [PiLp.add_apply,PiLp.smul_apply,actualCoreVariationTimeReadout_coordinate]
  refine Fin.cases ?_ (fun i => ?_) j
  · cases side <;>
      simp [actualProductPositiveJetRows,actualEndTensorJetArray,actualVariationJetReadout,
        actualVariationHessianReadout,actualVariationSign,Fin.sum_univ_succ,
        coneHodgeFirst,coneHodgeSecond,smul_add,smul_sub] <;> abel
  · simp only [actualVariationSign,Fin.cases_succ,actualVariationHessianReadout,
      PiLp.toLp_apply,one_smul]
    fin_cases i <;> cases side <;>
      simp [actualProductPositiveJetRows,actualEndTensorJetArray,actualVariationJetReadout,
        coneHodgeFirst,coneHodgeSecond,smul_add,smul_sub] <;> abel

#print axioms actualProductPositiveJetRows_add
#print axioms actualProductPositiveJetRows_smul
#print axioms actualEndTensorJetArray_add
#print axioms actualEndTensorJetArray_apply
#print axioms actualEndTensorPhysicalRows_jet_matrix
#print axioms actualEndTensorPhysicalRows_add
#print axioms actualCoreVariationTimeReadout_coordinate
#print axioms actualCoreVariationPhysicalRows_eq_time_hessian
end KnotHolonomy.ContractRevision20261030.ActualVariationPhysicalRows
end
