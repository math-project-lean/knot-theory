import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ChartInverseField
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Forward chart derivative identifies the original native field with its
literal Euclidean coefficient, for comparison of two actual native curves. -/
theorem actualInwardEuclideanChartVector_forward_readback (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∀ a ∈ (chartAt (EuclideanHalfSpace 4) p).source,
      (mfderiv I (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4)))
        (extChartAt I p) a) (actualNormalizedInwardVector x d n hn a) =
        actualInwardEuclideanChartVector x d n hn p ((extChartAt I p) a) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let e := chartAt (EuclideanHalfSpace 4) p
  dsimp only
  intro a ha
  have hd := (hasMFDerivAt_extChartAt (I := I) ha).mfderiv
  unfold actualInwardEuclideanChartVector actualInwardChartVector
  change (mfderiv I (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4)))
    (extChartAt I p) a) (actualNormalizedInwardVector x d n hn a) =
      tangentSpaceCastModel I (e (e.symm (I.symm (I (e a)))))
        ((mfderivWithin I I e e.source (e.symm (I.symm (I (e a)))))
          (actualNormalizedInwardVector x d n hn (e.symm (I.symm (I (e a))))))
  rw [I.left_inv,e.left_inv ha,mfderivWithin_of_mem_nhds (e.open_source.mem_nhds ha)]
  rw [hd]
  rfl

#print axioms actualInwardEuclideanChartVector_forward_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
