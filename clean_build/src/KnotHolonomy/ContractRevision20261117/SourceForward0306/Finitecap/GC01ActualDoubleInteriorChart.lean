import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualInteriorChart
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01DoubleInteriorSubset
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01DoubleEuclideanModel
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01OpenSubsetChart
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Original native interior chart, transported through the literal original
copy inclusion into the auxiliary double and the explicit full linear model. -/
def actualDoubleInteriorChart (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (side : Bool) (p : CapFilledCarrier x d n) :
    OpenPartialHomeomorph (ActualAuxiliaryDouble x d n hn) ((Fin 3 → ℝ) × ℝ) := by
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
  exact C.trans tangentNormalSplit4.toHomeomorph.toOpenPartialHomeomorph

theorem actualDoubleInteriorChart_source (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (side : Bool) (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    (actualDoubleInteriorChart x d n hn side p).source =
      inclusion (actualBoundary x d n hn) side ''
        ((chartAt (EuclideanHalfSpace 4) p).source ∩ (actualBoundary x d n hn)ᶜ) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  ext z
  change (z ∈ inclusion (actualBoundary x d n hn) side ''
      ((chartAt (EuclideanHalfSpace 4) p).source ∩ (actualBoundary x d n hn)ᶜ) ∧
        True) ↔ _
  simp only [Set.mem_univ,and_true]

theorem actualDoubleInteriorChart_center (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (side : Bool) (p : CapFilledCarrier x d n) (hp : p ∈ (actualBoundary x d n hn)ᶜ) :
    inclusion (actualBoundary x d n hn) side p ∈
      (actualDoubleInteriorChart x d n hn side p).source := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  rw [actualDoubleInteriorChart_source]
  exact ⟨p,⟨mem_chart_source (EuclideanHalfSpace 4) p,hp⟩,rfl⟩

#print axioms actualDoubleInteriorChart
#print axioms actualDoubleInteriorChart_source
#print axioms actualDoubleInteriorChart_center
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
