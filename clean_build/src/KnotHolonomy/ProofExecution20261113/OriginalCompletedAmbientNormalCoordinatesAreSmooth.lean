import KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 32000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold Module Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientLocalRegularity
open CompletionOrientedNormalFrame OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
attribute [local instance] CompletionNormalQuotientLocalRegularity.ambientFiberBundle

namespace KnotHolonomy.ProofExecution20261113.OriginalCompletedAmbientNormalCoordinatesAreSmooth

private theorem expandCoordinates (L : Model 2 →L[ℝ] Model 2) (w : Model 2) :
    L w = w 0 • L (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
      w 1 • L (EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
  have h := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr w
  rw [Fin.sum_univ_two] at h
  simp only [EuclideanSpace.basisFun_repr] at h
  simpa only [map_add, map_smul] using congrArg L h.symm

theorem the_completed_ambient_tangent_reads_the_physical_normal_coordinates_smoothly :
∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffOn ((𝓡 2).prod 𝓘(ℝ,Model 4)) 𝓘(ℝ,Model 2) ∞
      (fun v : AmbientTotal d => normalCoordinates d a v.proj
        ((completedTangentImage d v.proj).mkQ v.snd))
      ((Bundle.TotalSpace.proj : AmbientTotal d → Completion.Surface d) ⁻¹' (surfaceChart d a).target) := by
  intro K d a
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := G.surfaceT2
  let := G.surfaceSecondCountable
  let := CompletionNormalFiberBundle.normalFiberBundle d
  let := CompletionNormalVectorBundle.normalVectorBundle d
  let : ContMDiffVectorBundle ∞ (Model 2) (CompletedNormalFiber d) (𝓡 2) := by
    constructor
    intro e e' he he'
    obtain ⟨a, rfl⟩ := (show e ∈ Set.range
      (CompletionNormalQuotientTrivialization.quotientTrivialization d) from
        MemTrivializationAtlas.out (e := e))
    obtain ⟨b, rfl⟩ := (show e' ∈ Set.range
      (CompletionNormalQuotientTrivialization.quotientTrivialization d) from
        MemTrivializationAtlas.out (e := e'))
    exact CompletionNormalVectorBundle.actualCoordChange_smoothOn d a b
  dsimp only
  rw [(surfaceChart_spec d a).1]
  let raw := CompletionInducedNormalArea.rawNormalFrame d a
  let U := localBaseSet d a
  let e := CompletionNormalQuotientTrivialization.quotientTrivialization d a
  let := CompletionNormalFiberBundle.quotientTrivialization_memAtlas d a
  have hraw (j : Fin 2) : ContMDiffOn (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
      (fun p => Bundle.TotalSpace.mk' (Model 2) p (raw j p)) U := by
    have he : MapsTo (fun p => Bundle.TotalSpace.mk' (Model 2) p (raw j p)) U e.source :=
      fun _ hp => hp
    apply (e.contMDiffOn_iff he).mpr
    refine ⟨contMDiffOn_id, (contMDiffOn_const (c := EuclideanSpace.basisFun (Fin 2) ℝ j)).congr ?_⟩
    intro p hp
    have hloc : p ∈ localBaseSet d a := hp
    change (e ⟨p,raw j p⟩).2 = _
    have ht := CompletionNormalQuotientTrivialization.quotientTrivialization_fiber d a p hloc (raw j p)
    exact (congrArg Prod.snd ht).trans (by
      change localFiberEquiv d a p hloc (raw j p) = _
      simp [raw, CompletionInducedNormalArea.rawNormalFrame, hloc])
  have hinner (i j : Fin 2) : ContMDiffOn (𝓡 2) 𝓘(ℝ,ℝ) ∞
      (fun p => CompletionRelativeNormalMetric.relativeInnerCLM d p
        (orientedNormalFrame d a i p) (raw j p)) U := by
    intro p hp
    have h : ContMDiffWithinAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,ℝ)) ∞
        (fun q => Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial (Completion.Surface d) ℝ) q
          (CompletionRelativeNormalMetric.relativeInnerCLM d q
            (orientedNormalFrame d a i q) (raw j q))) U p := by
      apply ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := Model 2) (F₂ := Model 2)
      · exact (CompletionRelativeNormalMetric.relativeInnerCLM_smooth d).contMDiffAt.contMDiffWithinAt
      · exact (orientedNormalFrame_spec d a).1 i p hp
      · exact hraw j p hp
    simp only [contMDiffWithinAt_totalSpace] at h
    simpa using h.2
  have hc (j : Fin 2) : ContMDiffOn (𝓡 2) 𝓘(ℝ,Model 2) ∞
      (fun p => normalCoordinates d a p (raw j p)) U := by
    apply (((hinner 0 j).smul (contMDiffOn_const (c := EuclideanSpace.basisFun (Fin 2) ℝ 0))).add
      ((hinner 1 j).smul (contMDiffOn_const (c := EuclideanSpace.basisFun (Fin 2) ℝ 1)))).congr
    intro p _
    simp [normalCoordinates]
  let V := (Bundle.TotalSpace.proj : AmbientTotal d → Completion.Surface d) ⁻¹' U
  have hproj := localProjectionTotal_smoothOn d a
  have hcoord (j : Fin 2) : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ,Model 4)) 𝓘(ℝ,ℝ) ∞
      (fun v : AmbientTotal d => localProjection d a v.proj v.snd j) V :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contMDiff.comp_contMDiffOn
      (contMDiff_snd.comp_contMDiffOn hproj)
  have hvec (j : Fin 2) : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ,Model 4)) 𝓘(ℝ,Model 2) ∞
      (fun v : AmbientTotal d => normalCoordinates d a v.proj (raw j v.proj)) V :=
    (hc j).comp (contMDiff_fst.comp_contMDiffOn hproj) (fun _ hv => hv)
  apply (((hcoord 0).smul (hvec 0)).add ((hcoord 1).smul (hvec 1))).congr
  intro v hv
  have hp : v.proj ∈ localBaseSet d a := hv
  rw [← localFiberEquiv_inverse_projection d a v.proj hp v.snd]
  change _ = localProjection d a v.proj v.snd 0 • normalCoordinates d a v.proj (raw 0 v.proj) +
    localProjection d a v.proj v.snd 1 • normalCoordinates d a v.proj (raw 1 v.proj)
  simp only [raw, CompletionInducedNormalArea.rawNormalFrame, dite_eq_left hp]
  exact expandCoordinates ((normalCoordinates d a v.proj).comp
    (localFiberEquiv d a v.proj hp).symm.toContinuousLinearMap) (localProjection d a v.proj v.snd)

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffOn ((𝓡 2).prod 𝓘(ℝ,Model 4)) 𝓘(ℝ,Model 2) ∞
      (fun v : AmbientTotal d => normalCoordinates d a v.proj
        ((completedTangentImage d v.proj).mkQ v.snd))
      ((Bundle.TotalSpace.proj : AmbientTotal d → Completion.Surface d) ⁻¹' (surfaceChart d a).target) := the_completed_ambient_tangent_reads_the_physical_normal_coordinates_smoothly

end KnotHolonomy.ProofExecution20261113.OriginalCompletedAmbientNormalCoordinatesAreSmooth
