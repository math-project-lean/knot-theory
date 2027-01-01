import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PositiveSystemFromActualSeparation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ClosedDoubleNativeStarData
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06AbsolutePointNormalization
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PinnedGeneratorGC11Supplier
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PinnedSingleStarCut
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06GenuineClosedCapCofinal
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option warningAsError true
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

theorem actualDouble_capAndWholeSeparating (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0<n) :
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    PD06.SeparatingNeighborhoods 4 (Set.range (inclusion B true)) ∧ PD06.SeparatingNeighborhoods 4 (Set.univ : Set M) := by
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
  obtain ⟨Gen,gL,windows⟩ := actualDoubleCalibrationWindows x d n hn
  have W0 := actualCap_pinnedGeneratorGC11Data x d n hn () Gen gL
  dsimp only at W0
  obtain ⟨C,γ,hd,C',hB,h0,rad,src,tar,read,inv,fin,pull,phys,L,ii,RR,hRR,core⟩ := W0
  let D := buildGC02 DoubleModel BoundaryModel hd (some C) ()
  classical
  have rn0 (p : M) : (RR p).det ≠ 0 := by
    rcases (hRR p).2 with eq|eq
    · rw [eq];simp [ContinuousLinearMap.det]
    · rw [eq];change signedSeamReflection4.toLinearMap.det ≠ 0;rw [signedSeamReflection4_det];norm_num
  constructor
  · as_aux_lemma =>
      have c := PD06.actual_GC11_four_hull_in_neighborhood x d n hn Gen gL ii (fun p => (hRR p).1)
        core D.metric_smooth D.metric_symm D.metric_pos rn0 (isCompact_range (inclusion_continuous B true)).isClosed
      apply PD06.separating_from_hulls (h:=c)
      intro p;exact ⟨⟨(hRR p).1.symm ▸ W.atlas.mem_chart_source p,trivial⟩,trivial⟩
  · as_aux_lemma =>
      choose j hj V vo vp vs R rr rc using windows
      have rn (p : M) : (R p).det ≠ 0 := by
        rcases rr p with eq|eq
        · rw [eq];simp [ContinuousLinearMap.det]
        · rw [eq];change signedSeamReflection4.toLinearMap.det ≠ 0;rw [signedSeamReflection4_det];norm_num
      let data := PD06.actual_closed_double_native_data L D.metric D.metric_smooth D.metric_symm D.metric_pos V vo vp R _ rc
      have c := PD06.actual_GC11_four_hull_in_neighborhood x d n hn Gen gL j hj data D.metric_smooth D.metric_symm D.metric_pos rn isClosed_univ
      apply PD06.separating_from_hulls (h:=c)
      intro p;exact ⟨⟨(hj p).symm ▸ W.atlas.mem_chart_source p,trivial⟩,trivial⟩
#print axioms actualDouble_capAndWholeSeparating
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
