import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PinnedGeneratorGC11Supplier
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PinnedSingleStarCut
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06GenuineClosedCapCofinal
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

private theorem pinnedSupportAtlasClasses {x : TargetSpectralPoint}
    {d : SourceEndpointContracts.SourceWorkingDisk x} {n : ℕ} {hn : 0 < n}
    (W : GC01Data x d n hn) :
    (letI := W.atlas; IsManifold DoubleModel ∞ (ActualAuxiliaryDouble x d n hn)) ∧
    CompactSpace (ActualAuxiliaryDouble x d n hn) ∧ T2Space (ActualAuxiliaryDouble x d n hn) := by
  have H := W.certificate
  unfold ActualDoubleCertificate at H
  dsimp only at H
  obtain ⟨_, _, _, _, _, _, _, _, _, hA, _, hK, hT, _⟩ := H
  exact ⟨hA,hK,hT⟩

theorem actualCap_pinnedGlobalSupportAndStars
    (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    {Physical : Type*} (gphysical : Physical)
    (Gen : ActualDoubleGenerator x d n hn → OpenPartialHomeomorph (ActualAuxiliaryDouble x d n hn) DoubleCoordinates)
    (gL : ProducedGeneratorOrientationLaws x d n hn Gen (actualGC01Data x d n hn).atlas) :
    let W := actualGC01Data x d n hn
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    letI := W.atlas
    letI := (pinnedSupportAtlasClasses W).1
    letI := (pinnedSupportAtlasClasses W).2.1
    letI := (pinnedSupportAtlasClasses W).2.2
    letI := actualBoundaryChartedSpace x d n hn
    letI := actualBoundary_smoothAtlas x d n hn
    letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
    letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
    letI : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
    let F := range (inclusion B true)
    ∃ (i : M → ActualDoubleGenerator x d n hn),
      (∀ q,Gen (i q) = W.atlas.chartAt q) ∧
      let a := fun q : M => PD05.convertChartModel tangentNormalSplit4.symm
        (PD05.signedNativePointChart (Gen (i q)) (actualDoubleGeneratorCalibration x d n hn (i q) (Gen (i q) q)) (gL.2.1 _ _))
      ∃ (ac : ∀ q,q ∈ (a q).source) (z : PD05.supportH 4 F),
        PD05.positiveReadback 4 (PD05.trueFourPointOrientation a ac) z ∧
        ∀ (q : M),q ∈ F → ∀ (O : Set M),q ∈ O → IsOpen O →
        ∃ T : Set M,IsCompact T ∧ T ⊆ F ∧ T ⊆ O ∧
          (∃ V : Set M,IsOpen V ∧ q ∈ V ∧ V ∩ F ⊆ T) ∧
          ∀ t : T, Function.Injective (PD05.supportRestriction 4 (singleton_subset_iff.mpr t.property)) := by
  dsimp only
  let W := actualGC01Data x d n hn
  let B := actualBoundary x d n hn
  let M := ActualAuxiliaryDouble x d n hn
  letI := W.atlas
  letI := (pinnedSupportAtlasClasses W).1
  letI := (pinnedSupportAtlasClasses W).2.1
  letI := (pinnedSupportAtlasClasses W).2.2
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact

  have W0 := actualCap_pinnedGeneratorGC11Data x d n hn gphysical Gen gL
  dsimp only at W0
  obtain ⟨C,γ,hd,C',hB,h0,rad,src,tar,read,inv,fin,pull,phys,L,i,R,hR,core⟩ := W0
  let D := buildGC02 DoubleModel BoundaryModel hd (some C) gphysical
  have rn (p : M) : (R p).det ≠ 0 := by
    rcases (hR p).2 with eq|eq
    · rw [eq]; simp [ContinuousLinearMap.det]
    · rw [eq]; change signedSeamReflection4.toLinearMap.det ≠ 0; rw [signedSeamReflection4_det]; norm_num
  have fc := (isCompact_range (inclusion_continuous B true)).isClosed
  obtain ⟨z,pos,_⟩ := PD06.actual_GC11_four_cofinal_on_closed_clip x d n hn Gen gL i (fun p => (hR p).1)
    core D.metric_smooth D.metric_symm D.metric_pos rn fc
  exact ⟨i,fun p => (hR p).1,_,z,pos,PD05.pinned_boundary_star x d n hn Gen gL i (fun p => (hR p).1)
    core D.metric_smooth D.metric_symm D.metric_pos rn fc⟩
#print axioms actualCap_pinnedGlobalSupportAndStars
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
