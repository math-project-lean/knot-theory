import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualSeamOrientationReadback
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



theorem actualOriginalSeamPair_derivative (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (U : Set (CapFilledCarrier x d n)) (ε : ℝ) (hU : IsOpen U)
    (e : BoundedHalfProduct (actualBoundary x d n hn) ε ≃ₜ U)
    (he : ∀ z, e z ∈ subsetBoundary (actualBoundary x d n hn) U ↔
      z ∈ boundedHalfBoundary (actualBoundary x d n hn) ε)
    (p q : actualBoundary x d n hn) (u : (Fin 3 → ℝ) × ℝ) :
    let C := collarDoubleEuclideanSeam (actualBoundary x d n hn) U ε hU e he p
      (actualBoundaryPartialChart x d n hn p)
    let D := collarDoubleEuclideanSeam (actualBoundary x d n hn) U ε hU e he q
      (actualBoundaryPartialChart x d n hn q)
    u ∈ (C.symm.trans D).source →
      fderiv ℝ (fun v => D (C.symm v)) u =
        (fderiv ℝ ((actualBoundaryPartialChart x d n hn p).symm.trans
          (actualBoundaryPartialChart x d n hn q)) u.1).prodMap (ContinuousLinearMap.id ℝ ℝ) := by
  let C := collarDoubleEuclideanSeam (actualBoundary x d n hn) U ε hU e he p
    (actualBoundaryPartialChart x d n hn p)
  let D := collarDoubleEuclideanSeam (actualBoundary x d n hn) U ε hU e he q
    (actualBoundaryPartialChart x d n hn q)
  let B := (actualBoundaryPartialChart x d n hn p).symm.trans (actualBoundaryPartialChart x d n hn q)
  dsimp only
  intro hu
  have hb := (actualOriginalSeamPair_readback x d n hn U ε hU e he p q u hu).1
  have hdiff : DifferentiableAt ℝ B u.1 :=
    ((actualBoundaryPartialChart_transition_smooth x d n hn p q u.1 hb).contDiffAt
      (B.open_source.mem_nhds hb)).differentiableAt (by simp)
  have hd := HasFDerivAt.prodMap u hdiff.hasFDerivAt (hasFDerivAt_id u.2)
  have hrep : (fun v => D (C.symm v)) =ᶠ[𝓝 u] (fun v : (Fin 3 → ℝ) × ℝ => (B v.1,v.2)) := by
    filter_upwards [(C.symm.trans D).open_source.mem_nhds hu] with v hv
    exact (actualOriginalSeamPair_readback x d n hn U ε hU e he p q v hv).2
  exact (hd.congr_of_eventuallyEq hrep).fderiv

theorem actualOriginalSeamPair_det (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (U : Set (CapFilledCarrier x d n)) (ε : ℝ) (hU : IsOpen U)
    (e : BoundedHalfProduct (actualBoundary x d n hn) ε ≃ₜ U)
    (he : ∀ z, e z ∈ subsetBoundary (actualBoundary x d n hn) U ↔
      z ∈ boundedHalfBoundary (actualBoundary x d n hn) ε)
    (p q : actualBoundary x d n hn) (u : (Fin 3 → ℝ) × ℝ) :
    let C := collarDoubleEuclideanSeam (actualBoundary x d n hn) U ε hU e he p
      (actualBoundaryPartialChart x d n hn p)
    let D := collarDoubleEuclideanSeam (actualBoundary x d n hn) U ε hU e he q
      (actualBoundaryPartialChart x d n hn q)
    u ∈ (C.symm.trans D).source →
      (fderiv ℝ (fun v => D (C.symm v)) u).toLinearMap.det =
        (fderiv ℝ ((actualBoundaryPartialChart x d n hn p).symm.trans
          (actualBoundaryPartialChart x d n hn q)) u.1).toLinearMap.det := by
  dsimp only
  intro hu
  rw [actualOriginalSeamPair_derivative x d n hn U ε hU e he p q u hu]
  change ((fderiv ℝ ((actualBoundaryPartialChart x d n hn p).symm.trans
    (actualBoundaryPartialChart x d n hn q)) u.1).toLinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).det = _
  rw [LinearMap.det_prodMap,LinearMap.det_id,mul_one]

#print axioms actualOriginalSeamPair_derivative
#print axioms actualOriginalSeamPair_det
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
