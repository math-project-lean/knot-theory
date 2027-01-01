import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryCoordinateReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01BoundaryCoordinateSmoothness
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

theorem tangentialInsert_nativeBoundary_readback (z : nativeHalfBoundary4) :
    tangentialInsertCLM4 (nativeBoundaryEuclideanHomeomorph z) = z.val.val := by
  exact congrArg (fun w : nativeHalfBoundary4 => w.val.val)
    (nativeBoundaryEuclideanHomeomorph.symm_apply_apply z)

theorem actualBoundaryPartialChart_target_insert (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : actualBoundary x d n hn) (u : Fin 3 → ℝ) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    u ∈ (actualBoundaryPartialChart x d n hn p).target →
      tangentialInsertCLM4 u ∈ (extChartAt (modelWithCornersEuclideanHalfSpace 4) p.val).target := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  intro hu
  change u ∈ nativeBoundaryEuclideanHomeomorph ''
    {z : nativeHalfBoundary4 | z.val ∈ (chartAt (EuclideanHalfSpace 4) p.val).target} at hu
  obtain ⟨z,hz,rfl⟩ := hu
  rw [tangentialInsert_nativeBoundary_readback]
  refine ⟨z.val.property,?_⟩
  change I.symm (I z.val) ∈ (chartAt (EuclideanHalfSpace 4) p.val).target
  rwa [I.left_inv]

/-- Smoothness of the actual constructed boundary partial-chart transition
on its exact partial-equivalence source. Both maps are the original-coordinate
maps, as certified by the preceding readbacks. -/
theorem actualBoundaryPartialChart_transition_smooth (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : actualBoundary x d n hn) :
    ContDiffOn ℝ ∞
      (fun u => actualBoundaryPartialChart x d n hn q
        ((actualBoundaryPartialChart x d n hn p).symm u))
      ((actualBoundaryPartialChart x d n hn p).target ∩
        (actualBoundaryPartialChart x d n hn p).symm ⁻¹'
          (actualBoundaryPartialChart x d n hn q).source) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let ep := actualBoundaryPartialChart x d n hn p
  let eq := actualBoundaryPartialChart x d n hn q
  let D := ep.target ∩ ep.symm ⁻¹' eq.source
  have hs := (actualBoundaryCoordinateChange_smooth x d n hn p.val q.val).contDiffOn
  have hsub : D ⊆ {u | tangentialInsertCLM4 u ∈ (extChartAt I p.val).target ∧
      (extChartAt I p.val).symm (tangentialInsertCLM4 u) ∈
        (chartAt (EuclideanHalfSpace 4) q.val).source} := by
    intro u hu
    refine ⟨actualBoundaryPartialChart_target_insert x d n hn p u hu.1,?_⟩
    have hi := actualBoundaryPartialChart_inverse x d n hn p u hu.1
    rw [← hi]
    exact hu.2
  apply (hs.mono hsub).congr
  intro u hu
  funext i
  have hf := actualBoundaryPartialChart_forward x d n hn q (ep.symm u) hu.2 i
  have hi := actualBoundaryPartialChart_inverse x d n hn p u hu.1
  change eq (ep.symm u) i = _
  rw [hf,hi]
  rfl

#print axioms actualBoundaryPartialChart_target_insert
#print axioms actualBoundaryPartialChart_transition_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
