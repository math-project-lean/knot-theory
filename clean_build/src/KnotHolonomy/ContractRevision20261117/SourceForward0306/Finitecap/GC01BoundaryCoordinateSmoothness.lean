import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01BoundaryEuclideanModel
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

def tangentialProjectCLM4 : EuclideanSpace ℝ (Fin 4) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi (fun i : Fin 3 => EuclideanSpace.proj i.succ)

/-- The literal zero-normal restriction of original F chart changes is
C-infinity on its actual overlap. No smooth boundary-atlas premise occurs. -/
theorem actualBoundaryCoordinateChange_smooth (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    let D : Set (Fin 3 → ℝ) := {u | tangentialInsertCLM4 u ∈ (extChartAt I p).target ∧
      (extChartAt I p).symm (tangentialInsertCLM4 u) ∈ (chartAt (EuclideanHalfSpace 4) q).source}
    ContMDiffOn (modelWithCornersSelf ℝ (Fin 3 → ℝ))
      (modelWithCornersSelf ℝ (Fin 3 → ℝ)) ∞
      (fun u => tangentialProjectCLM4
        (extChartAt I q ((extChartAt I p).symm (tangentialInsertCLM4 u)))) D := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let J := modelWithCornersSelf ℝ (Fin 3 → ℝ)
  let K := modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))
  let D : Set (Fin 3 → ℝ) := {u | tangentialInsertCLM4 u ∈ (extChartAt I p).target ∧
      (extChartAt I p).symm (tangentialInsertCLM4 u) ∈ (chartAt (EuclideanHalfSpace 4) q).source}
  have hi : ContMDiffOn J K ∞ tangentialInsertCLM4 D :=
    tangentialInsertCLM4.contDiff.contDiffOn.contMDiffOn
  have hp : ContMDiffOn J I ∞
      (fun u => (extChartAt I p).symm (tangentialInsertCLM4 u)) D :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).comp hi (fun u hu => hu.1)
  have hq : ContMDiffOn J K ∞
      (fun u => extChartAt I q ((extChartAt I p).symm (tangentialInsertCLM4 u))) D :=
    (contMDiffOn_extChartAt (I := I) (n := ∞) (x := q)).comp hp (fun u hu => hu.2)
  have ht : ContMDiffOn K J ∞ tangentialProjectCLM4 Set.univ :=
    tangentialProjectCLM4.contDiff.contDiffOn.contMDiffOn
  exact ht.comp hq (fun _ _ => Set.mem_univ _)

#print axioms tangentialProjectCLM4
#print axioms actualBoundaryCoordinateChange_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
