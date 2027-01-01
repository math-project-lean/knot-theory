import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ClosedDoubleNativeStarData
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06AbsolutePointNormalization
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PinnedGeneratorGC11Supplier
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06PinnedSingleStarCut
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06GenuineClosedCapCofinal
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open Set Filter Bundle Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

private theorem pinnedDoubleCalibrationWindows (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (W : GC01Data x d n hn)
    (G : ActualDoubleGenerator x d n hn → OpenPartialHomeomorph (ActualAuxiliaryDouble x d n hn) DoubleCoordinates)
    (H : ProducedGeneratorOrientationLaws x d n hn G W.atlas) :
    let M := ActualAuxiliaryDouble x d n hn
    ∀ p : M, ∃ i : ActualDoubleGenerator x d n hn, G i = W.atlas.chartAt p ∧
        ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ (G i).source ∧
        ∃ R : DoubleCoordinates →L[ℝ] DoubleCoordinates, (R = ContinuousLinearMap.id ℝ _ ∨ R = signedSeamReflection4) ∧
          ∀ y ∈ U,0 < R.det * actualDoubleGeneratorCalibration x d n hn i (G i y) := by
  intro M
  obtain ⟨⟨J,hJ⟩,sq,loc,_⟩ := H
  intro p
  let i := J p
  let c := W.atlas.chartAt p
  have hp : p ∈ c.source := W.atlas.mem_chart_source p
  have h1 : c p ∈ c.target := c.map_source hp
  have he := hJ p
  have loc' : ∀ᶠ v in 𝓝 (c p),actualDoubleGeneratorCalibration x d n hn i v =
      actualDoubleGeneratorCalibration x d n hn i (c p) := by
    apply loc
    rw [he]; exact h1
  obtain ⟨V,hV,vo,pV⟩ := mem_nhds_iff.mp loc'
  let U := c.source ∩ c ⁻¹' V
  have uo : IsOpen U := c.continuousOn.isOpen_inter_preimage c.open_source vo
  refine ⟨i,he,U,uo,⟨hp,pV⟩,?_,?_⟩
  · rw [he]; exact inter_subset_left
  · let a := actualDoubleGeneratorCalibration x d n hn i (c p)
    have a2 : a^2 = 1 := sq _ _
    by_cases a0 : 0 < a
    · refine ⟨ContinuousLinearMap.id ℝ _,Or.inl rfl,?_⟩
      intro y hy
      rw [he,hV hy.2]
      simpa [ContinuousLinearMap.det] using a0
    · refine ⟨signedSeamReflection4,Or.inr rfl,?_⟩
      intro y hy
      rw [he,hV hy.2]
      change 0 < signedSeamReflection4.toLinearMap.det * a
      rw [signedSeamReflection4_det]; nlinarith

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

theorem actualDouble_pinnedAbsoluteAndCap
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
      ∃ (ac : ∀ q,q ∈ (a q).source) (v : PD06.AbsoluteH M 4),
        PD05.positiveReadback 4 (PD05.trueFourPointOrientation a ac) ((PD06.absoluteToUnivSupport M 4).hom.hom v) ∧
        PD05.positiveReadback 4 (PD05.trueFourPointOrientation a ac) ((PD06.absoluteRestriction M 4 F).hom v) := by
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
  obtain ⟨C,γ,hd,C',hB,h0,rad,src,tar,read,inv,fin,pull,phys,L,_,_,_,_⟩ := W0
  let D := buildGC02 DoubleModel BoundaryModel hd (some C) gphysical
  have windows := pinnedDoubleCalibrationWindows x d n hn W Gen gL
  classical
  choose j hj V vo vp vs R rr rc using windows
  have rn (p : M) : (R p).det ≠ 0 := by
    rcases rr p with eq|eq
    · rw [eq];simp [ContinuousLinearMap.det]
    · rw [eq];change signedSeamReflection4.toLinearMap.det ≠ 0;rw [signedSeamReflection4_det];norm_num
  let data := PD06.actual_closed_double_native_data L D.metric D.metric_smooth D.metric_symm D.metric_pos V vo vp R _ rc
  obtain ⟨z,hz,rest⟩ := PD06.actual_GC11_four_cofinal_on_closed_clip x d n hn Gen gL j hj data D.metric_smooth D.metric_symm D.metric_pos rn isClosed_univ
  let equiv := (PD06.absoluteToUnivSupport M 4).toLinearEquiv
  refine ⟨j,hj,(fun p => ⟨⟨(hj p).symm ▸ W.atlas.mem_chart_source p,trivial⟩,trivial⟩),equiv.symm z,?_,?_⟩
  · change PD05.positiveReadback 4 _ (equiv (equiv.symm z))
    rw [equiv.apply_symm_apply];exact hz
  · change PD05.positiveReadback 4 _ (PD05.supportRestriction 4 (subset_univ _) (equiv (equiv.symm z)))
    rw [equiv.apply_symm_apply];exact (rest _ _).1
#print axioms actualDouble_pinnedAbsoluteAndCap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
