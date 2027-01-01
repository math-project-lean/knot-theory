import KnotHolonomy.ContractRevision20261029.ActualNormalFourSourceL2

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The normal-cover source readout of the actual trace and self-dual
exterior output of an arbitrary physical two-tensor is the same signed
normal four-row matrix. This is pointwise off the axis and requires no
smoothness, end-tail location, or extra target field.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualNormalTensorOutputRows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeTensorTraceLast NativeMetricTraceBasis
open NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualNormalFourSourceL2 ActualNormalPhysicalSelfDualRows ActualNormalPhysicalFourRowDictionary
open ActualNormalCoulombCoefficients ActualNormalDualRowTests

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

include hS in
theorem actualNormalTensorOutput_fourRows
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (T : CovariantTensor S.bundle 2)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (r : Fin 4) :
    actualNormalTensorSourceRows S s z0
      (nativeNormalTensorPullback S s (nativeTensorTraceLast S.metricData.metric T))
      (nativeNormalTensorPullback S s (nativeTensorSelfDualOutput S.bundle S.metricData.metric T))
      r z.val =
      actualCoulombTargetSign r • normalFourJetReadout S s z0 z.val
        (normalFrozenTensorArray S s z0 T z.val) r := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let F := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
    (nativeTensorExteriorOutput S.bundle T)
  have hr := actualNormalTensorSourceRows_physical S s z0
    (nativeTensorTraceLast S.metricData.metric T) F z r
  have hdict := congrFun (actualPhysicalFourRows_normal_frozen S hS s z0 hz0 T z) r
  have ht : nativeTensorTraceLast S.metricData.metric T (coverPoint nu (S.atlas.charts s).chart z)
      ![] = ∑ i : Fin 4, T (coverPoint nu (S.atlas.charts s).chart z)
        ![metricFrame S.metricData.metric (coverPoint nu (S.atlas.charts s).chart z) i,
          metricFrame S.metricData.metric (coverPoint nu (S.atlas.charts s).chart z) i] := by
    rw [nativeTensorTraceLast_zero]
    simp only [actualMetricTraceTensor,ContinuousMultilinearMap.constOfIsEmpty_apply,
      actualTwoTensor_trace_eq_metricFrame]
  change actualNormalTensorSourceRows S s z0 _ (nativeNormalTensorPullback S s
    (fun q => (F q).toContinuousMultilinearMap)) r z.val = _
  rw [hr,hdict]
  refine Fin.cases ?_ (fun k => ?_) r
  · simp only [actualNormalSourceFourRows,actualCoulombTargetSign,Fin.cases_zero,ite_true,
      neg_one_smul,ht]
  · simp only [actualNormalSourceFourRows,actualCoulombTargetSign,Fin.cases_succ,
      Fin.succ_ne_zero,ite_false,one_smul,F,nativeTensorExteriorOutput]
    rfl

#print axioms actualNormalTensorOutput_fourRows
end KnotHolonomy.ContractRevision20261030.ActualNormalTensorOutputRows
end
