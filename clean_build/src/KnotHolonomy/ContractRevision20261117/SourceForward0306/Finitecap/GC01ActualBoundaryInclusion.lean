import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundarySmoothAtlas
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

/-- The actual boundary inclusion into the original four-dimensional F is
smooth for the constructed boundary atlas and the original native F atlas.
This follows from its exact zero-normal insertion coordinate formula. -/
theorem actualBoundary_inclusion_smooth (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    ContMDiff (modelWithCornersSelf ℝ (Fin 3 → ℝ))
      (modelWithCornersEuclideanHalfSpace 4) ∞
      (Subtype.val : actualBoundary x d n hn → CapFilledCarrier x d n) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let J := modelWithCornersSelf ℝ (Fin 3 → ℝ)
  let K := modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))
  intro p
  let ep := actualBoundaryPartialChart x d n hn p
  have hp : p ∈ ep.source := actualBoundaryPartialChart_center x d n hn p
  have hc : ContMDiffOn J J ∞ ep ep.source :=
    contMDiffOn_extChartAt (I := J) (n := ∞) (x := p)
  have hins : ContMDiffOn J K ∞ tangentialInsertCLM4 Set.univ :=
    tangentialInsertCLM4.contDiff.contDiffOn.contMDiffOn
  have hi : ContMDiffOn J K ∞ (fun b => tangentialInsertCLM4 (ep b)) ep.source :=
    hins.comp hc (fun _ _ => Set.mem_univ _)
  have hnmap : MapsTo (fun b => tangentialInsertCLM4 (ep b)) ep.source
      (extChartAt I p.val).target := by
    intro b hb
    exact actualBoundaryPartialChart_target_insert x d n hn p (ep b) (ep.map_source hb)
  have hf : ContMDiffOn J I ∞
      (fun b => (extChartAt I p.val).symm (tangentialInsertCLM4 (ep b))) ep.source :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) p.val).comp hi hnmap
  have heq : ∀ b ∈ ep.source, b.val =
      (extChartAt I p.val).symm (tangentialInsertCLM4 (ep b)) := by
    intro b hb
    have h := actualBoundaryPartialChart_inverse x d n hn p (ep b) (ep.map_source hb)
    rw [ep.left_inv hb] at h
    exact h
  have hlocal : ContMDiffOn J I ∞ (Subtype.val : actualBoundary x d n hn → CapFilledCarrier x d n)
      ep.source := hf.congr heq
  exact (hlocal p hp).contMDiffAt (ep.open_source.mem_nhds hp)

#print axioms actualBoundary_inclusion_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
