import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualFullModelJacobian
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualFixedTubeCenter
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 300000
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceCapFullModelDiffeomorph
open SourceCapFilledChartedSpace SourceCapSmoothChartReadback
open SourceCapNativeChartSmoothTransition SourceCapAxisChartCompatibility

theorem actualAxisModel_native_readback (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : CapSurface x) (a : CapSmoothFullDomain x d p) :
    capAxisCoordinatePartialDiffeomorph x d n hn p q (capFullModelEmbedding x d p a) =
      capFullModelEmbedding x d q (capNativeChartTransition x d n hn p q a) := by
  have ha : a ∈ (capFullModelChart x d p).source := by
    rw [capFullModelChart_source]
    trivial
  have hi := (capFullModelChart x d p).left_inv ha
  exact congrArg
    (fun b => capFullModelEmbedding x d q (capNativeChartTransition x d n hn p q b)) hi

theorem actualAxisModel_source (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : CapSurface x) (a : CapSmoothFullDomain x d p)
    (ha : a ∈ (capNativeChartTransition x d n hn p q).source) :
    capFullModelEmbedding x d p a ∈ (capAxisCoordinatePartialDiffeomorph x d n hn p q).source := by
  have hap : a ∈ (capFullModelChart x d p).source := by
    rw [capFullModelChart_source]
    trivial
  have hi := (capFullModelChart x d p).left_inv hap
  change ((capFullModelEmbedding x d p a ∈ (capFullModelChart x d p).target ∧
    (capFullModelChart x d p).symm (capFullModelEmbedding x d p a) ∈
      (capNativeChartTransition x d n hn p q).source) ∧
    capNativeChartTransition x d n hn p q
      ((capFullModelChart x d p).symm (capFullModelEmbedding x d p a)) ∈
        (capFullModelChart x d q).source)
  refine ⟨⟨(capFullModelChart x d p).map_source hap,?_⟩,?_⟩
  · exact hi.symm ▸ ha
  · rw [capFullModelChart_source]
    trivial

/-- Differentiated ORIGINAL model-conjugation identity on the actual overlap.
All three maps and both model factors are the retained original ones. -/
theorem actualAxisModel_tangent_chain (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : CapSurface x) (a : CapSmoothFullDomain x d p)
    (ha : a ∈ (capNativeChartTransition x d n hn p q).source) (v : E2 × E2) :
    (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4)
      (capAxisCoordinatePartialDiffeomorph x d n hn p q) (capFullModelEmbedding x d p a))
      ((mfderiv NativeCapProductModel (modelWithCornersEuclideanHalfSpace 4)
        (fun b : CapSmoothFullDomain x d p => capFullModelEmbedding x d p b) a) v) =
    (mfderiv NativeCapProductModel (modelWithCornersEuclideanHalfSpace 4)
      (fun b : CapSmoothFullDomain x d q => capFullModelEmbedding x d q b)
      (capNativeChartTransition x d n hn p q a : CapSmoothFullDomain x d q))
      ((mfderiv NativeCapProductModel NativeCapProductModel
        (fun b : CapSmoothFullDomain x d p =>
          (capNativeChartTransition x d n hn p q b : CapSmoothFullDomain x d q)) a) v) := by
  let I := modelWithCornersEuclideanHalfSpace 4
  let S := capAxisCoordinatePartialDiffeomorph x d n hn p q
  have hs := ((S.contMDiffOn_toFun _ (actualAxisModel_source x d n hn p q a ha)).contMDiffAt
    (S.open_source.mem_nhds (actualAxisModel_source x d n hn p q a ha))).mdifferentiableAt (by simp)
  have hp := (capFullModelEmbedding_smooth x d p a).mdifferentiableAt (by simp)
  have hq := (capFullModelEmbedding_smooth x d q
    (capNativeChartTransition x d n hn p q a : CapSmoothFullDomain x d q)).mdifferentiableAt (by simp)
  have ht0 : ContMDiffAt NativeCapProductModel NativeCapProductModel ∞
      (fun b : CapSmoothFullDomain x d p =>
        (capNativeChartTransition x d n hn p q b : CapSmoothFullDomain x d q)) a :=
    (capNativeChartTransition_smoothOn x d n hn p q a ha).contMDiffAt
      ((capNativeChartTransition x d n hn p q).open_source.mem_nhds ha)
  have hl := hs.hasMFDerivAt.comp a hp.hasMFDerivAt
  have hr := hq.hasMFDerivAt.comp a (ht0.mdifferentiableAt (by simp)).hasMFDerivAt
  have he : (fun b : CapSmoothFullDomain x d p =>
      S (capFullModelEmbedding x d p b)) =ᶠ[𝓝 a]
    (fun b : CapSmoothFullDomain x d p =>
      capFullModelEmbedding x d q (capNativeChartTransition x d n hn p q b)) :=
    Filter.Eventually.of_forall (actualAxisModel_native_readback x d n hn p q)
  have hleft := congrArg (fun L => L v) hl.mfderiv
  have hright := congrArg (fun L => L v) (hr.congr_of_eventuallyEq he).mfderiv
  exact hleft.symm.trans hright

#print axioms actualAxisModel_native_readback
#print axioms actualAxisModel_source
#print axioms actualAxisModel_tangent_chain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
