import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryAtlas
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryOverlapSmooth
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

/-- The actual original F boundary is a smooth three-manifold in the explicitly
constructed boundary atlas. Compatibility is proved from the original F
charts, not supplied as an extra geometric hypothesis. -/
theorem actualBoundary_smoothAtlas (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := actualBoundaryChartedSpace x d n hn
    IsManifold (modelWithCornersSelf ℝ (Fin 3 → ℝ)) ∞ (actualBoundary x d n hn) := by
  letI := actualBoundaryChartedSpace x d n hn
  refine { compatible := ?_ }
  intro e f he hf
  change e ∈ range (actualBoundaryPartialChart x d n hn) at he
  change f ∈ range (actualBoundaryPartialChart x d n hn) at hf
  obtain ⟨p,rfl⟩ := he
  obtain ⟨q,rfl⟩ := hf
  let ep := actualBoundaryPartialChart x d n hn p
  let eq := actualBoundaryPartialChart x d n hn q
  have hpq := actualBoundaryPartialChart_transition_smooth x d n hn p q
  have hqp := actualBoundaryPartialChart_transition_smooth x d n hn q p
  change
    ContDiffOn ℝ ∞ (fun u => eq (ep.symm u))
      ((id : (Fin 3 → ℝ) → (Fin 3 → ℝ)) ⁻¹' (ep.target ∩ ep.symm ⁻¹' eq.source) ∩
        range (id : (Fin 3 → ℝ) → (Fin 3 → ℝ))) ∧
    ContDiffOn ℝ ∞ (fun u => ep (eq.symm u))
      ((id : (Fin 3 → ℝ) → (Fin 3 → ℝ)) ⁻¹' (eq.target ∩ eq.symm ⁻¹' ep.source) ∩
        range (id : (Fin 3 → ℝ) → (Fin 3 → ℝ)))
  simpa only [preimage_id,range_id,inter_univ] using And.intro hpq hqp

#print axioms actualBoundary_smoothAtlas
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
