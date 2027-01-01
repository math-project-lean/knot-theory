import KnotHolonomy.ContractRevision20261029.ActualWeakCurvatureASDCore
import KnotHolonomy.ContractRevision20261029.ActualEndTensorCoreConvergence
import KnotHolonomy.ContractRevision20261029.ActualSeamOrientationMatching

set_option synthInstance.maxHeartbeats 1000000

/-! Actual Hodge parallelism passes ASD through the literal native jet.
These smooth-core identities will be passed to the SAME canonical weak
curvature derivative using the already proved original H2 convergence. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff BigOperators ENNReal Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualASDCurvatureJetRows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261020.NativeProductEndTangentBasis
open KnotHolonomy.ContractRevision20261020.NativeProductEndAdjointFrame
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261020.NativeEndTranslation
open KnotHolonomy.ContractRevision20261020.NativeOriginalProductEndASDRows
open KnotHolonomy.ContractRevision20261021.ActualTwoFormCore
open KnotHolonomy.ContractRevision20261021.ActualTwoFormNativeSlice
open KnotHolonomy.ContractRevision20261021.ActualHodgeNativeSlices
open KnotHolonomy.ContractRevision20261021.ActualHodgeSmoothTensor
open KnotHolonomy.ContractRevision20261021.ActualNativeJetSlotAlgebra
open KnotHolonomy.ContractRevision20261021.CoreDerivative
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open ActualEndTensorReadout ActualSeamOrientationMatching ActualWeakCurvatureASDCore

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

theorem actualASD_nativeJetSlice
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hASD : ∀ q, ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q) = -(F q)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (hF : SmoothTensor AdjointModel (fun q => (F q).toContinuousMultilinearMap))
      (j : ℕ) (q : ASDGeometry.Complement S.completion)
      (leading : Fin j → TangentSpace (𝓡 4) q),
      ASDGeometry.hodgeAt S.completion S.metricData.metric q
        (actualTwoFormNativeSlice S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis F hF j q leading) =
      -(actualTwoFormNativeSlice S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis F hF j q leading) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hF j q leading
  rw [← actualHodge_nativeJetSlice_eq S.bundle S.adjoint
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    S.metricData.metric S.reference S.nativeAdjoint F hF j q leading]
  apply ContinuousAlternatingMap.ext
  intro tail
  simp only [ContinuousAlternatingMap.neg_apply,actualTwoFormNativeSlice_apply,
    nativeSmoothTensorJet_eq_jetAt]
  have hstar : (fun x => (ASDGeometry.hodgeAt S.completion S.metricData.metric x (F x)).toContinuousMultilinearMap) =
      (fun x => (-1 : ℝ) • (F x).toContinuousMultilinearMap) := by
    funext x
    rw [hASD]
    apply ContinuousMultilinearMap.ext
    intro v
    change -(F x v) = (-1 : ℝ) • (F x v)
    rw [neg_one_smul]
  rw [hstar]
  simpa only [neg_one_smul] using jetAt_const_smul_of_smoothTensor AdjointModel
    S.metricData.metric S.nativeAdjoint.val S.nativeAdjoint.property.1
    (fun x => (F x).toContinuousMultilinearMap) hF (-1 : ℝ) j q
    (nativeJetConcat 2 j leading tail)

set_option maxHeartbeats 500000 in
/-- The original smooth ASD core has the exact ASD row in the last two
slots of its literal covariant derivative, with the original seam sign. -/
theorem actualASDCore_end_firstJet_row
    (a : TwoFormCore S 2)
    (hASD : ∀ q, ASDGeometry.hodgeAt S.completion S.metricData.metric q (a.form q) = -(a.form q))
    (z0 : Circle) (side : Bool) (direction : Fin 4) (i : Fin 3)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualEndTensorComponent S (originalCoreCovariantDerivative S hS 2 1 a.core).val.val
      z0 side ![direction,0,i.succ] p + (if side then (1 : ℝ) else -1) •
      actualEndTensorComponent S (originalCoreCovariantDerivative S hS 2 1 a.core).val.val
        z0 side ![direction,(coneHodgeFirst i).succ,(coneHodgeSecond i).succ] p = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let q := nativeProductEndPoint S.completion side p
  let e := actualProductEndFrame S.completion nu z0 side (p.1.val,p.2) hp
  let H := nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
  have hF : SmoothTensor AdjointModel (fun x => (a.form x).toContinuousMultilinearMap) := by
    rw [← a.tensor_eq]
    exact a.core.val.property.1
  let Fslice : ASDClosedGraph.TwoForm S.bundle := fun x =>
    actualTwoFormNativeSlice S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis a.form hF 1 x
      (fun _ => e direction)
  have hs : ASDGeometry.hodgeAt S.completion S.metricData.metric q (Fslice q) = -(Fslice q) :=
    actualASD_nativeJetSlice S a.form hASD hF 1 q (fun _ => e direction)
  have hself : ASDClosedGraph.selfDualPart S.bundle S.metricData.metric Fslice q = 0 := by
    change (1 / 2 : ℝ) • (Fslice q + ASDGeometry.hodgeAt S.completion S.metricData.metric q (Fslice q)) = 0
    rw [hs,add_neg_cancel]
    module
  have hrow := actualProductEndASD_curvature_row S hS Fslice z0 side (p.1.val,p.2) hp ht hself i
  have hH := congrArg H hrow
  simp only [map_add,map_smul,map_zero] at hH
  rw [actualProductEndOrientationSign_value d S.completion nu hS.metric.1 z0 side _ _] at hH
  have hj (j k : Fin 4) :
      Fslice q ![e j,e k] =
        nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
          a.core.val.val a.core.val.property.1 q ![e direction,e j,e k] := by
    rw [actualTwoFormNativeSlice_apply]
    change nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
      (fun x => (a.form x).toContinuousMultilinearMap) hF q ![e direction,e j,e k] = _
    have he : (⟨(fun x => (a.form x).toContinuousMultilinearMap),hF⟩ :
        {T : CovariantTensor S.bundle 2 // SmoothTensor AdjointModel T}) =
        ⟨a.core.val.val,a.core.val.property.1⟩ := Subtype.ext a.tensor_eq.symm
    have hvalue := congrArg (fun T : {T : CovariantTensor S.bundle 2 // SmoothTensor AdjointModel T} =>
      nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
        T.val T.property q ![e direction,e j,e k]) he
    exact hvalue
  have hr (j k : Fin 4) :
      actualEndTensorComponent S (originalCoreCovariantDerivative S hS 2 1 a.core).val.val
        z0 side ![direction,j,k] p = H (Fslice q ![e j,e k]) := by
    rw [hj]
    change H (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
      a.core.val.val a.core.val.property.1 q (fun l => e (![direction,j,k] l))) = _
    congr 2
    funext l
    fin_cases l <;> rfl
  rw [hr,hr]
  exact hH

#print axioms actualASD_nativeJetSlice
#print axioms actualASDCore_end_firstJet_row
end KnotHolonomy.ContractRevision20261029.ActualASDCurvatureJetRows
end
