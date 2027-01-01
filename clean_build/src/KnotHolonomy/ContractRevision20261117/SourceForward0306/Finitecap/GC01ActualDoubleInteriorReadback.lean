import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDoubleInteriorChart
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryCoordinateReadback
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- On each original interior copy the doubled chart is precisely the
original native coordinate map followed by the fixed tangent-normal split. -/
theorem actualDoubleInteriorChart_forward (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (side : Bool) (p b : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    b ∈ (chartAt (EuclideanHalfSpace 4) p).source ∩ (actualBoundary x d n hn)ᶜ →
      actualDoubleInteriorChart x d n hn side p (inclusion (actualBoundary x d n hn) side b) =
        tangentNormalSplit4 (extChartAt (modelWithCornersEuclideanHalfSpace 4) p b) := by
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
  intro hb
  change tangentNormalSplit4 (C (inclusion B side b)) = _
  apply congrArg tangentNormalSplit4
  have hm : inclusion B side b ∈ inclusion B side '' S := ⟨b,hb,rfl⟩
  dsimp only [C]
  rw [openSubsetChart_apply _ _ _ _ _ _ _ _ hm]
  rfl

#print axioms actualDoubleInteriorChart_forward
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
