import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDifferential
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

def actualScalarCoordinateDerivative (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (f : CapFilledCarrier x d n → ℝ) (p : CapFilledCarrier x d n) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  exact (tangentSpaceCastModel (modelWithCornersSelf ℝ ℝ) (f p)).toContinuousLinearMap.comp
    ((mfderiv I (modelWithCornersSelf ℝ ℝ) f p).comp
      (tangentSpaceCastModel I p).symm.toContinuousLinearMap)

theorem actualScalarCoordinateDerivative_hasFDeriv (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (f : CapFilledCarrier x d n → ℝ) (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    MDifferentiableAt (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ ℝ) f p →
    HasFDerivWithinAt (writtenInExtChartAt (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ ℝ) p f)
      (actualScalarCoordinateDerivative x d n hn f p) (Set.range (modelWithCornersEuclideanHalfSpace 4))
      (extChartAt (modelWithCornersEuclideanHalfSpace 4) p p) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  intro h
  exact h.hasMFDerivAt.2

theorem actualWeightedBoundaryHeight_coordinateDerivative_source (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i : ActualBoundaryChartIndex x d n hn) (p : CapFilledCarrier x d n)
    (hp : p ∈ actualBoundary x d n hn) (hs : p ∈ actualBoundaryChartSource x d n hn i) :
    actualScalarCoordinateDerivative x d n hn (actualWeightedBoundaryHeight x d n hn i) p =
      (actualBoundaryPartition x d n hn i) p • actualBoundaryChartHeight_coordinateDerivative x d n hn i p := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let a := extChartAt I p p
  have hinv : (extChartAt I p).symm a = p := (extChartAt I p).left_inv (by
    simpa only [extChartAt, OpenPartialHomeomorph.extend_source] using mem_chart_source (EuclideanHalfSpace 4) p)
  have hmem : a ∈ Set.range I := ⟨chartAt (EuclideanHalfSpace 4) p p,rfl⟩
  have hu := I.uniqueDiffOn a hmem
  have hw := actualScalarCoordinateDerivative_hasFDeriv x d n hn (actualBoundaryPartition x d n hn i) p
    ((actualBoundaryPartition x d n hn i).contMDiff.mdifferentiable (by simp) p)
  have hh := actualScalarCoordinateDerivative_hasFDeriv x d n hn (actualBoundaryChartHeight x d n hn i) p
    ((((actualBoundaryChartHeight_smoothOn x d n hn i) p hs).contMDiffAt
      ((SourceCapFilledChartedSpace.capFilledChartAt x d n hn i.val.val).open_source.mem_nhds hs)).mdifferentiableAt (by simp))
  have hg := actualScalarCoordinateDerivative_hasFDeriv x d n hn (actualWeightedBoundaryHeight x d n hn i) p
    ((actualWeightedBoundaryHeight_smooth x d n hn i).mdifferentiable (by simp) p)
  have hprod := hw.mul hh
  have hvw : writtenInExtChartAt I (modelWithCornersSelf ℝ ℝ) p (actualBoundaryPartition x d n hn i) a =
      (actualBoundaryPartition x d n hn i) p := by
    change (actualBoundaryPartition x d n hn i) ((extChartAt I p).symm a) = _
    rw [hinv]
  have hvh : writtenInExtChartAt I (modelWithCornersSelf ℝ ℝ) p (actualBoundaryChartHeight x d n hn i) a = 0 := by
    change actualBoundaryChartHeight x d n hn i ((extChartAt I p).symm a) = 0
    rw [hinv]
    exact actualBoundaryChartHeight_zero x d n hn i p hp hs
  rw [hvw, hvh, zero_smul, add_zero] at hprod
  exact (hg.fderivWithin hu).symm.trans (hprod.fderivWithin hu)

theorem actualWeightedBoundaryHeight_mfderiv_outside (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i : ActualBoundaryChartIndex x d n hn) (p : CapFilledCarrier x d n)
    (hs : p ∉ actualBoundaryChartSource x d n hn i) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ ℝ)
      (actualWeightedBoundaryHeight x d n hn i) p = 0 := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  have hnots : p ∉ tsupport (actualBoundaryPartition x d n hn i) :=
    fun h => hs (actualBoundaryPartition_subordinate x d n hn i h)
  have heq : actualWeightedBoundaryHeight x d n hn i =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := by
    filter_upwards [(isClosed_tsupport (actualBoundaryPartition x d n hn i)).isOpen_compl.mem_nhds hnots] with q hq
    have hw : (actualBoundaryPartition x d n hn i) q = 0 := by
      by_contra h
      exact hq (subset_closure h)
    change (actualBoundaryPartition x d n hn i) q * actualBoundaryChartHeight x d n hn i q = 0
    rw [hw, zero_mul]
  exact ((hasMFDerivAt_const (I := modelWithCornersEuclideanHalfSpace 4) (c := (0 : ℝ)) (x := p)).congr_of_eventuallyEq heq).mfderiv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualWeightedBoundaryHeight_coordinateDerivative_source
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualWeightedBoundaryHeight_mfderiv_outside
