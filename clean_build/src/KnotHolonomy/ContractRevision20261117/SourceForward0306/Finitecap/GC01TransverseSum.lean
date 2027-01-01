import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01Transverse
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


theorem actualWeightedBoundaryHeight_coordinateDerivative_outside (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i : ActualBoundaryChartIndex x d n hn) (p : CapFilledCarrier x d n)
    (hs : p ∉ actualBoundaryChartSource x d n hn i) :
    actualScalarCoordinateDerivative x d n hn (actualWeightedBoundaryHeight x d n hn i) p = 0 := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  unfold actualScalarCoordinateDerivative
  dsimp only
  rw [actualWeightedBoundaryHeight_mfderiv_outside x d n hn i p hs]
  simp

/-- Actual dr is strictly positive on the common inward normal in the
preferred native chart. The scalar target tangent is explicitly cast to ℝ. -/
theorem actualBoundaryDefiningCandidate_inward_derivative_pos (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) (hp : p ∈ actualBoundary x d n hn) :
    0 < actualScalarCoordinateDerivative x d n hn (actualBoundaryDefiningCandidate x d n hn) p
      (WithLp.toLp 2 (Pi.single (0 : Fin 4) 1)) := by
  classical
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let z := extChartAt I p p
  let v : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (Pi.single (0 : Fin 4) 1)
  let w := fun i : ActualBoundaryChartIndex x d n hn => (actualBoundaryPartition x d n hn i) p
  let a := fun i : ActualBoundaryChartIndex x d n hn =>
    if p ∈ actualBoundaryChartSource x d n hn i then
      actualBoundaryChartHeight_coordinateDerivative x d n hn i p v else 1
  have ha : ∀ i, 0 < a i := by
    intro i
    dsimp [a]
    split_ifs with hs
    · exact actualBoundaryChartHeight_inward_derivative_positive x d n hn i p hp hs
    · norm_num
  have hw : ∀ i, 0 ≤ w i := fun i => (actualBoundaryPartition x d n hn).nonneg i p
  have hw1 : ∑ i, w i = 1 := by
    have h := actualBoundaryPartition_sum x d n hn p hp
    rwa [finsum_eq_sum_of_fintype] at h
  have hterm : ∀ i, actualScalarCoordinateDerivative x d n hn
      (actualWeightedBoundaryHeight x d n hn i) p v = w i * a i := by
    intro i
    by_cases hs : p ∈ actualBoundaryChartSource x d n hn i
    · rw [actualWeightedBoundaryHeight_coordinateDerivative_source x d n hn i p hp hs]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, a, if_pos hs, w]
    · rw [actualWeightedBoundaryHeight_coordinateDerivative_outside x d n hn i p hs]
      have hw0 : w i = 0 := by
        by_contra h
        exact hs (actualBoundaryPartition_subordinate x d n hn i (subset_closure h))
      simp [hw0]
  have hmem : z ∈ Set.range I := ⟨chartAt (EuclideanHalfSpace 4) p p,rfl⟩
  have hu := I.uniqueDiffOn z hmem
  have hsum := HasFDerivWithinAt.sum (fun (i : ActualBoundaryChartIndex x d n hn) (_ : i ∈ Finset.univ) =>
    actualScalarCoordinateDerivative_hasFDeriv x d n hn (actualWeightedBoundaryHeight x d n hn i) p
      ((actualWeightedBoundaryHeight_smooth x d n hn i).mdifferentiable (by simp) p))
  have hactual := actualScalarCoordinateDerivative_hasFDeriv x d n hn (actualBoundaryDefiningCandidate x d n hn) p
    ((actualBoundaryDefiningCandidate_smooth x d n hn).mdifferentiable (by simp) p)
  have hfun : writtenInExtChartAt I (modelWithCornersSelf ℝ ℝ) p (actualBoundaryDefiningCandidate x d n hn) =
      ∑ i, writtenInExtChartAt I (modelWithCornersSelf ℝ ℝ) p (actualWeightedBoundaryHeight x d n hn i) := by
    funext q
    change (∑ i, actualWeightedBoundaryHeight x d n hn i ((extChartAt I p).symm q)) =
      (∑ i, fun t => actualWeightedBoundaryHeight x d n hn i ((extChartAt I p).symm t)) q
    simp only [Finset.sum_apply]
  rw [hfun] at hactual
  have heq : actualScalarCoordinateDerivative x d n hn (actualBoundaryDefiningCandidate x d n hn) p =
      ∑ i, actualScalarCoordinateDerivative x d n hn (actualWeightedBoundaryHeight x d n hn i) p :=
    (hactual.fderivWithin hu).symm.trans (hsum.fderivWithin hu)
  rw [heq]
  simp only [ContinuousLinearMap.sum_apply]
  change 0 < ∑ i, actualScalarCoordinateDerivative x d n hn (actualWeightedBoundaryHeight x d n hn i) p v
  simp_rw [hterm]
  exact partition_normal_coefficient_positive w a hw ha hw1

theorem actualBoundaryDefiningCandidate_mfderiv_ne_zero (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) (hp : p ∈ actualBoundary x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ ℝ)
      (actualBoundaryDefiningCandidate x d n hn) p ≠ 0 := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  intro hz
  have h := actualBoundaryDefiningCandidate_inward_derivative_pos x d n hn p hp
  unfold actualScalarCoordinateDerivative at h
  dsimp only at h
  rw [hz] at h
  simpa using h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualBoundaryDefiningCandidate_inward_derivative_pos
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualBoundaryDefiningCandidate_mfderiv_ne_zero
