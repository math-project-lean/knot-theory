import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ChartTaylor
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

theorem actualNormalizedInwardVector_normal_pos (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) (hp : p ∈ actualBoundary x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    0 < ((tangentSpaceCastModel (modelWithCornersEuclideanHalfSpace 4) p)
      (actualNormalizedInwardVector x d n hn p)).ofLp 0 := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let r := actualBoundaryDefiningCandidate x d n hn
  let L := actualScalarCoordinateDerivative x d n hn r p
  let v := tangentSpaceCastModel I p (actualNormalizedInwardVector x d n hn p)
  let e : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (Pi.single (0 : Fin 4) 1)
  have hnonneg : ∀ z : EuclideanSpace ℝ (Fin 4), 0 ≤ z.ofLp 0 → 0 ≤ L z :=
    actualScalarCoordinateDerivative_inward_nonneg x d n hn r p hp
      (actualBoundaryDefiningCandidate_zero x d n hn p hp)
      (actualBoundaryDefiningCandidate_nonneg x d n hn)
      ((actualBoundaryDefiningCandidate_smooth x d n hn).contMDiffAt.mdifferentiableAt (by simp))
  have hLe : 0 < L e := actualBoundaryDefiningCandidate_inward_derivative_pos x d n hn p hp
  have hLv : L v = 1 := by
    rw [actualScalarDerivative_coordinate_readback]
    exact actualNormalizedInwardVector_unit_speed x d n hn p
      (actualBoundary_subset_positiveSpeedRegion x d n hn hp)
  have hformula := halfspace_covector_normal_formula L hnonneg v
  change 0 < v.ofLp 0
  by_contra hv
  have hle := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hv) hLe.le
  rw [←hformula,hLv] at hle
  norm_num at hle

#print axioms actualNormalizedInwardVector_normal_pos
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
