import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ChartField
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

theorem actualInwardChartVector_smoothOn (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) :
    ContMDiffOn (modelWithCornersEuclideanHalfSpace 4)
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) ∞
      (actualInwardChartVector x d n hn p) (actualInwardChartDomain x d n hn p) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let e := chartAt (EuclideanHalfSpace 4) p
  have hinv := (contMDiffOn_chart_symm (I := I) (n := ∞) (x := p)).mono
    (show actualInwardChartDomain x d n hn p ⊆ e.target from inter_subset_left)
  have hs := (actualNormalizedInwardVector_smoothOn x d n hn).comp hinv
    (fun q hq => hq.2)
  have he := (contMDiffOn_chart (I := I) (n := ∞) (x := p)).contMDiffOn_tangentMapWithin
    (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp) e.open_source.uniqueMDiffOn
  have hpushed := he.comp hs (by
    intro q hq
    change e.symm q ∈ e.source
    exact e.symm.map_source hq.1)
  exact (contMDiff_snd_tangentBundle_modelSpace (EuclideanHalfSpace 4) I).contMDiffOn (s := Set.univ) |>.comp
    hpushed (fun _ _ => mem_univ _)

#print axioms actualInwardChartVector_smoothOn
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
