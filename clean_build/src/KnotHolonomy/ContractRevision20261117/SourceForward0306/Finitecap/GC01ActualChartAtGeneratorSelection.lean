import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDoubleSmoothAtlas
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDoubleOrientedGenerators
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

theorem actualDoubleChartAt_generatorSelection (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (ε : ℝ) (hε : 0 < ε) (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n)
    (H : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) ≃ₜ
      ↥(range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)))
    (hH : ∀ z, (H z).val = γ z.val)
    (hU : IsOpen (range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)))
    (hi : ∀ b ∈ actualBoundary x d n hn, γ (b,0) = b)
    (hr : ∀ z, actualBoundaryDefiningCandidate x d n hn (H z).val = z.val.2) :
    let B := actualBoundary x d n hn
    let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
    let e := collarProductHomeomorph B ε γ H
    ∀ he : ∀ z, e z ∈ subsetBoundary B U ↔ z ∈ boundedHalfBoundary B ε,
    let G := actualDoubleGeneratorChart x d n hn U ε hU e he
    let C := actualDoubleChartedSpaceOfCollar x d n hn ε hε γ H hH hU hi hr
    ∃ J : ActualAuxiliaryDouble x d n hn → ActualDoubleGenerator x d n hn,
      ∀ z, G (J z) = C.chartAt z := by
  classical
  dsimp only
  intro he
  let B := actualBoundary x d n hn
  let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
  let e := collarProductHomeomorph B ε γ H
  let G := actualDoubleGeneratorChart x d n hn U ε hU e he
  let C := actualDoubleChartedSpaceOfCollar x d n hn ε hε γ H hH hU hi hr
  have hGC : range G = C.atlas := actualDoubleGeneratorChart_range x d n hn U ε hU e he
  have h : ∀ z, ∃ j, G j = C.chartAt z := by
    intro z
    change C.chartAt z ∈ range G
    rw [hGC]
    exact C.chart_mem_atlas z
  exact ⟨fun z => Classical.choose (h z), fun z => Classical.choose_spec (h z)⟩

#print axioms actualDoubleChartAt_generatorSelection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
