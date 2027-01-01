import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC02ExactCompactTopDegree

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114 ActualCapInteriorProductForms075

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "I4" => 𝓘(ℝ,E4)

def originalComplexCoordinateTopForm (a : ActualNativeTopForm x d n hn)
    (p : M) (z : E4) : E4 [⋀^Fin 4]→L[ℝ] ℂ := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  let c := chartAt E4 p
  exact (a.val (c.symm z)).compContinuousLinearMap
    (mfderiv I4 I4 c.symm z ∘SL (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)

theorem originalComplexCoordinateTopForm_smooth (a : ActualNativeTopForm x d n hn) (p : M) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    ContDiffOn ℝ ∞ (originalComplexCoordinateTopForm x d n hn a p) (chartAt E4 p).target := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  exact a.property p

def originalTopCoefficient (a : ActualNativeTopForm x d n hn)
    (p : M) (z : E4) : ℂ :=
  originalComplexCoordinateTopForm x d n hn a p z (fun i => EuclideanSpace.basisFun (Fin 4) ℝ i)

theorem originalTopCoefficient_eq_zero_of_form_zero (a : ActualNativeTopForm x d n hn)
    (p : M) (z : E4) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    a.val ((chartAt E4 p).symm z) = 0 → originalTopCoefficient x d n hn a p z = 0 := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  intro h
  let c := chartAt E4 p
  change (a.val (c.symm z)).compContinuousLinearMap
      (mfderiv I4 I4 c.symm z ∘SL (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
      (fun i => EuclideanSpace.basisFun (Fin 4) ℝ i) = 0
  rw [h]
  rfl

theorem originalTopCoefficient_continuous (a : ActualNativeTopForm x d n hn) (p : M) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    ContinuousOn (originalTopCoefficient x d n hn a p) (chartAt E4 p).target := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  let w : Fin 4 → E4 := fun i => EuclideanSpace.basisFun (Fin 4) ℝ i
  let L : (E4 [⋀^Fin 4]→L[ℝ] ℂ) →ₗ[ℝ] ℂ :=
    { toFun := fun B => B w, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let K : (E4 [⋀^Fin 4]→L[ℝ] ℂ) →L[ℝ] ℂ :=
    L.mkContinuous (∏ i, ‖w i‖) (fun B => by
      change ‖B w‖ ≤ _ * ‖B‖
      rw [mul_comm]
      exact B.le_opNorm w)
  exact K.continuous.comp_continuousOn (originalComplexCoordinateTopForm_smooth x d n hn a p).continuousOn

#print axioms originalComplexCoordinateTopForm_smooth
#print axioms originalTopCoefficient_continuous
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC02
