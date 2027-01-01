import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryPartialChart
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

theorem openSubsetChart_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    (e : U ≃ₜ V) (x0 : X) (y0 : Y) (x : X) (hx : x ∈ U) :
    openSubsetChart U V hU hV e x0 y0 x = (e ⟨x,hx⟩).val := by
  classical
  change (if h : x ∈ U then (e ⟨x,h⟩).val else y0) = _
  exact dif_pos hx

theorem openSubsetChart_symm_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    (e : U ≃ₜ V) (x0 : X) (y0 : Y) (y : Y) (hy : y ∈ V) :
    (openSubsetChart U V hU hV e x0 y0).symm y = (e.symm ⟨y,hy⟩).val := by
  classical
  change (if h : y ∈ V then (e.symm ⟨y,h⟩).val else x0) = _
  exact dif_pos hy

/-- Exact original-coordinate forward readback, including the original
ordered three tangential coordinates. -/
theorem actualBoundaryPartialChart_forward (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p b : actualBoundary x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    b ∈ (actualBoundaryPartialChart x d n hn p).source →
      ∀ i : Fin 3, actualBoundaryPartialChart x d n hn p b i =
        (extChartAt (modelWithCornersEuclideanHalfSpace 4) p.val b.val).ofLp i.succ := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  intro hb i
  change b ∈ {b : actualBoundary x d n hn |
    b.val ∈ (chartAt (EuclideanHalfSpace 4) p.val).source} at hb
  dsimp only [actualBoundaryPartialChart]
  rw [openSubsetChart_apply _ _ _ _ _ _ _ b hb]
  rfl

/-- The actual boundary chart inverse is the original F chart inverse after
zero-normal insertion, not an arbitrary three-dimensional inverse. -/
theorem actualBoundaryPartialChart_inverse (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : actualBoundary x d n hn) (u : Fin 3 → ℝ) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    u ∈ (actualBoundaryPartialChart x d n hn p).target →
      ((actualBoundaryPartialChart x d n hn p).symm u).val =
        (extChartAt (modelWithCornersEuclideanHalfSpace 4) p.val).symm (tangentialInsertCLM4 u) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  intro hu
  change u ∈ nativeBoundaryEuclideanHomeomorph '' {z : nativeHalfBoundary4 |
    z.val ∈ (chartAt (EuclideanHalfSpace 4) p.val).target} at hu
  dsimp only [actualBoundaryPartialChart]
  rw [openSubsetChart_symm_apply _ _ _ _ _ _ _ u hu]
  let I := modelWithCornersEuclideanHalfSpace 4
  have hi : I (nativeBoundaryEuclideanHomeomorph.symm u).val = tangentialInsertCLM4 u := rfl
  have hinv : I.symm (tangentialInsertCLM4 u) = (nativeBoundaryEuclideanHomeomorph.symm u).val := by
    rw [← hi,I.left_inv]
  change (chartAt (EuclideanHalfSpace 4) p.val).symm
    (nativeBoundaryEuclideanHomeomorph.symm u).val =
    (chartAt (EuclideanHalfSpace 4) p.val).symm (I.symm (tangentialInsertCLM4 u))
  rw [hinv]

#print axioms actualBoundaryPartialChart_forward
#print axioms actualBoundaryPartialChart_inverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
