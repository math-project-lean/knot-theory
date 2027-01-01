import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08OrderedSmoothPoleConsumer

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open GC01
abbrev DG08DoubleCoordinates := (Fin 3 → ℝ) × ℝ
abbrev DG08DoubleModel := modelWithCornersSelf ℝ DG08DoubleCoordinates

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (W : GC01Data x d n hn)

private theorem qualifiedDoubleInteriorAtlas :
    letI := W.atlas
    IsManifold DG08DoubleModel ∞ (ActualAuxiliaryDouble x d n hn) ∧
    ∀ p, actualDoubleInteriorChart x d n hn true p ∈ atlas DG08DoubleCoordinates (ActualAuxiliaryDouble x d n hn) := by
  have H := W.certificate
  unfold ActualDoubleCertificate at H
  dsimp only at H
  obtain ⟨_,_,_,_,_,_,_,_,_,hA,hAtlas,_⟩ := H
  refine ⟨hA,?_⟩
  intro p
  letI := W.atlas
  change actualDoubleInteriorChart x d n hn true p ∈ W.atlas.atlas
  rw [hAtlas]
  exact Or.inr ⟨(true,p),rfl⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- The closed-manifold consumer uses the actual certified first copy,
not merely a topological embedding or a smooth map in an auxiliary atlas. -/
theorem smooth_actualInterior_firstCopy
    (IM : ModelWithCorners ℝ E H)
    (g : C(M,ActualCapInterior x d n hn)) :
    letI := capFilledChartedSpace x d n hn
    letI := W.atlas
    let IC := modelWithCornersEuclideanHalfSpace 4
    ContMDiff IM IC ∞ (fun a => (g a).val) →
      ContMDiff IM DG08DoubleModel ∞ (fun a => W.firstCopy (g a).val) := by
  letI := capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  letI := W.atlas
  letI := (qualifiedDoubleInteriorAtlas x d n hn W).1
  let IC := modelWithCornersEuclideanHalfSpace 4
  dsimp only
  intro hg a
  let p := (g a).val
  let e := actualDoubleInteriorChart x d n hn true p
  let c := chartAt (EuclideanHalfSpace 4) p
  have hmax : e ∈ IsManifold.maximalAtlas DG08DoubleModel ∞ (ActualAuxiliaryDouble x d n hn) :=
    IsManifold.subset_maximalAtlas ((qualifiedDoubleInteriorAtlas x d n hn W).2 p)
  have hsrc : W.firstCopy p ∈ e.source :=
    actualDoubleInteriorChart_center x d n hn true p (g a).property
  let h : M → DG08DoubleCoordinates := fun b => tangentNormalSplit4 (extChartAt IC p (g b).val)
  have hca : p ∈ (extChartAt IC p).source := by
    rw [extChartAt_source]
    exact mem_chart_source _ _
  have heA : ContMDiffAt IC (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) ∞ (extChartAt IC p) p :=
    (contMDiffOn_extChartAt (I := IC) (x := p)).contMDiffAt (by
      exact c.open_source.mem_nhds (mem_chart_source _ _))
  have hh : ContMDiffAt IM DG08DoubleModel ∞ h a :=
    (tangentNormalSplit4.contDiff.contMDiff.contMDiffAt).comp a (heA.comp a (hg a))
  have hE (b : M) (hb : (g b).val ∈ c.source) :
      e (W.firstCopy (g b).val) = h b :=
    actualDoubleInteriorChart_forward x d n hn true p (g b).val ⟨hb,(g b).property⟩
  have htar : h a ∈ e.target := by
    rw [←hE a (mem_chart_source _ _)]
    exact e.map_source hsrc
  apply ((contMDiffAt_symm_of_mem_maximalAtlas hmax htar).comp a hh).congr_of_eventuallyEq
  have hc := (c.open_source.preimage (continuous_subtype_val.comp g.continuous)).mem_nhds
    (show a ∈ (fun b => (g b).val) ⁻¹' c.source from mem_chart_source _ _)
  filter_upwards [hc] with b hb
  change W.firstCopy (g b).val = e.symm (h b)
  rw [←hE b hb]
  exact (e.left_inv (by
    unfold e
    rw [actualDoubleInteriorChart_source]
    exact ⟨(g b).val,⟨hb,(g b).property⟩,rfl⟩)).symm

#print axioms smooth_actualInterior_firstCopy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
