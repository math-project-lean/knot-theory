import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDoubleOrientedGenerators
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

/-- Mixed seam to original-interior transition uses the actual native collar
forward map and a fixed copy's signed time. The original boundary inverse,
all overlap domains and the exact resulting native map are matched here. -/







theorem actualDoubleRawInteriorCalibration_locallyConstant (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (side : Bool) (p : CapFilledCarrier x d n) (u : (Fin 3 → ℝ) × ℝ)
    (hu : u ∈ (actualDoubleInteriorChart x d n hn side p).target) :
    ∀ᶠ v in 𝓝 u, actualDoubleRawInteriorCalibration x d n side p v =
      actualDoubleRawInteriorCalibration x d n side p u := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let z := I.symm (tangentNormalSplit4.symm u)
  have hz : z ∈ (SourceCapFilledChartedSpace.capFilledChartAt x d n hn p).target := by
    change z ∈ (chartAt (EuclideanHalfSpace 4) p).target
    exact hu.2.1.2
  have hc : ContinuousAt (fun v : (Fin 3 → ℝ) × ℝ => I.symm (tangentNormalSplit4.symm v)) u :=
    I.continuous_symm.continuousAt.comp tangentNormalSplit4.symm.continuous.continuousAt
  have he := hc.eventually (actualFilledCoordinateCalibration_locallyConstant x d n hn p z hz)
  filter_upwards [he] with v hv
  exact congrArg (fun r : ℝ => (if side then 1 else -1) * r) hv

theorem actualDoubleGeneratorCalibration_locallyConstant (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (U : Set (CapFilledCarrier x d n)) (ε : ℝ) (hU : IsOpen U)
    (e : BoundedHalfProduct (actualBoundary x d n hn) ε ≃ₜ U)
    (he : ∀ z, e z ∈ subsetBoundary (actualBoundary x d n hn) U ↔
      z ∈ boundedHalfBoundary (actualBoundary x d n hn) ε)
    (i : ActualDoubleGenerator x d n hn) (u : (Fin 3 → ℝ) × ℝ)
    (hu : u ∈ (actualDoubleGeneratorChart x d n hn U ε hU e he i).target) :
    ∀ᶠ v in 𝓝 u, actualDoubleGeneratorCalibration x d n hn i v =
      actualDoubleGeneratorCalibration x d n hn i u := by
  cases i with
  | inl q => exact actualDoubleRawInteriorCalibration_locallyConstant x d n hn q.1 q.2 u hu
  | inr p => exact actualSeamCoordinateCalibration_locallyConstant x d n hn U ε hU e he p u hu

#print axioms actualDoubleRawInteriorCalibration_locallyConstant
#print axioms actualDoubleGeneratorCalibration_locallyConstant
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
