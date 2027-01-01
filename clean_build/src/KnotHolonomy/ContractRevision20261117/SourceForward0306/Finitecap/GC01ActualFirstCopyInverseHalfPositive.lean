import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualCollarCoordinateGerm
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

/-- Jacobian of the inverse of the exact same original collar chart, taken
within its positive half-domain, including zero. No ambient inverse
differentiability is assumed at the seam. -/
theorem actualLocalCollar_inverse_half_det_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : actualBoundary x d n hn) (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∀ C : OrientedLocalBoundaryFlowChart (actualBoundary x d n hn) γ p.val,
    ∀ b ∈ C.domain ∩ actualBoundary x d n hn, ∀ t ∈ Set.Ico 0 C.time,
    let z := boundaryTimeEncode4 (extChartAt I p.val b) t
    0 < (fderivWithin ℝ (C.chart.symm : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (C.chart.target ∩ positiveHalf4) (C.chart z)).toLinearMap.det := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  dsimp only
  intro C b hb t ht
  let z := boundaryTimeEncode4 (extChartAt I p.val b) t
  let e := C.chart
  let S := e.source ∩ positiveHalf4
  let T := e.target ∩ positiveHalf4
  have hz : z ∈ S := C.encode_mem b hb t ht
  have hST : MapsTo e S T := fun w hw =>
    ⟨e.map_source hw.1,(C.positive w hw.1).1.mpr hw.2⟩
  have hy := hST hz
  have hr : range I = positiveHalf4 := by
    ext w
    constructor
    · rintro ⟨a,ha⟩
      exact ha ▸ a.property
    · intro hw
      exact ⟨⟨w,hw⟩,rfl⟩
  have hus : UniqueDiffOn ℝ S := by
    change UniqueDiffOn ℝ (e.source ∩ positiveHalf4)
    rw [← hr,Set.inter_comm]
    exact I.uniqueDiffOn.inter e.open_source
  have hp := C.positive_jacobian b hb t ht
  change 0 < (fderiv ℝ (e : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) z).toLinearMap.det at hp
  have hd : DifferentiableAt ℝ (e : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) z := by
    by_contra h
    rw [fderiv_zero_of_not_differentiableAt h] at hp
    simp at hp
  have hi := (C.inverse_smooth (e z) hy).differentiableWithinAt (by simp)
  have hc := hi.hasFDerivWithinAt.comp z (hd.hasFDerivAt.hasFDerivWithinAt (s := S)) hST
  have he : (fun w : EuclideanSpace ℝ (Fin 4) => w) =ᶠ[𝓝[S] z]
      (fun w => e.symm (e w)) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (e.left_inv hw.1).symm
  have hu := hus z hz
  have hh := (hc.congr_of_eventuallyEq he (e.left_inv hz.1).symm).fderivWithin hu
  have hid := ((hasFDerivAt_id z).hasFDerivWithinAt (s := S)).fderivWithin hu
  let A := fderiv ℝ (e : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) z
  let B := fderivWithin ℝ (e.symm : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) T (e z)
  have hBA : (B.toLinearMap.comp A.toLinearMap) = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) => L v) (hh.symm.trans hid)
  have hone := congrArg LinearMap.det hBA
  rw [LinearMap.det_comp,LinearMap.det_id] at hone
  change 0 < B.toLinearMap.det
  exact pos_of_mul_pos_left (hone.symm ▸ zero_lt_one) hp.le

#print axioms actualLocalCollar_inverse_half_det_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
