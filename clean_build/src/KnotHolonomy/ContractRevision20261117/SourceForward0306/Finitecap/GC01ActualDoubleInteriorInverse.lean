import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDoubleInteriorReadback
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- The inverse of the actual doubled interior chart uses the original chart
inverse and the original copy inclusion, after the fixed linear model inverse. -/
theorem actualDoubleInteriorChart_inverse (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (side : Bool) (p : CapFilledCarrier x d n) (u : (Fin 3 → ℝ) × ℝ) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    u ∈ (actualDoubleInteriorChart x d n hn side p).target →
      (actualDoubleInteriorChart x d n hn side p).symm u =
        inclusion (actualBoundary x d n hn) side
          ((extChartAt (modelWithCornersEuclideanHalfSpace 4) p).symm (tangentNormalSplit4.symm u)) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let B := actualBoundary x d n hn
  let S := (chartAt (EuclideanHalfSpace 4) p).source ∩ Bᶜ
  let T := (extChartAt I p).target ∩ {z : EuclideanSpace ℝ (Fin 4) | 0 < z.ofLp 0}
  have hS : IsOpen S := (chartAt (EuclideanHalfSpace 4) p).open_source.inter
    (actualBoundary_closed x d n hn).isOpen_compl
  let E : (inclusion B side '' S) ≃ₜ T :=
    (doubleInteriorSubsetHomeomorph B S side).symm.trans
      (actualInteriorChartHomeomorph x d n hn p)
  let C := openSubsetChart (inclusion B side '' S) T
    (inclusion_image_open B S hS (fun _ h => h.2) side)
    (actualInteriorChart_target_open x d n hn p) E (inclusion B side p) 0
  intro hu
  have hm : tangentNormalSplit4.symm u ∈ T := hu.2
  change C.symm (tangentNormalSplit4.symm u) = _
  dsimp only [C]
  rw [openSubsetChart_symm_apply _ _ _ _ _ _ _ _ hm]
  rfl

#print axioms actualDoubleInteriorChart_inverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
