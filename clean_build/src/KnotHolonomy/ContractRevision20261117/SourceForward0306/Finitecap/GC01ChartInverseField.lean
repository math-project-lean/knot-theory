import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ChartNormal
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

/-- The actual extended-chart inverse differential recovers the SAME native
normalized field from its actual Euclidean coefficients. -/
theorem actualInwardEuclideanChartVector_inverse_readback (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∀ z ∈ (extChartAt I p).target,
      (mfderivWithin (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) I
        (extChartAt I p).symm (range I) z) (actualInwardEuclideanChartVector x d n hn p z) =
        actualNormalizedInwardVector x d n hn ((extChartAt I p).symm z) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let e := chartAt (EuclideanHalfSpace 4) p
  dsimp only
  intro z hz
  have ht : I.symm z ∈ e.target := hz.2
  have hs : e.symm (I.symm z) ∈ e.source := e.map_target ht
  have hd := (hasMFDerivAt_extChartAt (I := I) hs).mfderiv
  have hc := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := I) hz
  unfold actualInwardEuclideanChartVector actualInwardChartVector
  change (mfderivWithin (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) I
    (extChartAt I p).symm (range I) z)
    (tangentSpaceCastModel I (e (e.symm (I.symm z)))
      ((mfderivWithin I I e e.source (e.symm (I.symm z)))
        (actualNormalizedInwardVector x d n hn (e.symm (I.symm z))))) = _
  rw [mfderivWithin_of_mem_nhds (e.open_source.mem_nhds hs)]
  change ((mfderivWithin (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) I
    (extChartAt I p).symm (range I) z).comp
      (mfderiv I I e (e.symm (I.symm z))))
      (actualNormalizedInwardVector x d n hn (e.symm (I.symm z))) = _
  rw [←hd]
  exact congrArg (fun L => L (actualNormalizedInwardVector x d n hn ((extChartAt I p).symm z))) hc

#print axioms actualInwardEuclideanChartVector_inverse_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
