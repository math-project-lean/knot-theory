import KnotHolonomy.ProofExecution20261113.OriginalCompletedAmbientNormalCoordinatesAreSmooth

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
open OriginalCompletedAmbientNormalCoordinatesAreSmooth

namespace KnotHolonomy.ProofExecution20261113.OriginalCorePhysicalNormalCoordinatesVarySmoothly

def corePhysicalCoordinates {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) (p : PuncturedSource d) :
    TangentSpace (𝓡∂ 4) (globalProperTransform d p) →L[ℝ] Model 2 :=
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  (normalCoordinates d a (Completion.surfaceCore d p)).comp
    ((coreNormalTransport d p).toContinuousLinearMap.comp (compactTangentImage d p).mkQL)

theorem corePhysicalCoordinates_full_value :
    @corePhysicalCoordinates = (fun (K : Representative) (d : ImmersedDisk K)
        (a : Completion.Surface d) (p : PuncturedSource d) =>
      let G := CompletionGeometryAssembly.geometryData d
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := G.surfaceCharts
      letI := G.surfaceManifold
      (normalCoordinates d a (Completion.surfaceCore d p)).comp
        ((coreNormalTransport d p).toContinuousLinearMap.comp (compactTangentImage d p).mkQL)) := rfl

theorem the_core_physical_coordinates_recover_the_normal_and_vary_smoothly :
∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let C := fun p : PuncturedSource d =>
      (normalCoordinates d a (Completion.surfaceCore d p)).comp
        ((coreNormalTransport d p).toContinuousLinearMap.comp (compactTangentImage d p).mkQL)
    (∀ p ∈ goodCorePatch d a, ∀ v : TangentSpace (𝓡∂ 4) (globalProperTransform d p),
      C p v =
        normalCoordinates d a (Completion.surfaceCore d p)
          (coreNormalTransport d p ((compactTangentImage d p).mkQ v)) ∧
      normalVector d a (Completion.surfaceCore d p) (C p v) =
        coreNormalTransport d p ((compactTangentImage d p).mkQ v) ∧
      (C p v = 0 ↔ v ∈ compactTangentImage d p)) ∧
    ∀ {E H Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
      [TopologicalSpace Z] [ChartedSpace H Z] (I : ModelWithCorners ℝ E H)
      (U : Set Z) (p : Z → PuncturedSource d)
      (v : ∀ z, TangentSpace (𝓡∂ 4) (globalProperTransform d (p z))),
      MapsTo p U (goodCorePatch d a) → ContMDiffOn I (𝓡∂ 2) ∞ p U →
      ContMDiffOn I (𝓡∂ 4).tangent ∞
        (fun z => (⟨globalProperTransform d (p z), v z⟩ : TangentBundle (𝓡∂ 4) (GlobalBlowup d))) U →
      ContMDiffOn I 𝓘(ℝ,Model 2) ∞ (fun z => C (p z) (v z)) U := by
  intro K d a
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  constructor
  · intro p hp v
    have hloc : Completion.surfaceCore d p ∈ (surfaceChart d a).target := hp
    rw [(surfaceChart_spec d a).1] at hloc
    have he : normalVector d a (Completion.surfaceCore d p) (corePhysicalCoordinates d a p v) =
        coreNormalTransport d p ((compactTangentImage d p).mkQ v) :=
      (normalCoordinates_spec d a (Completion.surfaceCore d p) hloc).2.1 _
    refine ⟨rfl, he, ?_⟩
    change corePhysicalCoordinates d a p v = 0 ↔ v ∈ compactTangentImage d p
    constructor
    · intro hz
      rw [hz, map_zero] at he
      apply (Submodule.Quotient.mk_eq_zero (compactTangentImage d p)).mp
      apply (coreNormalTransport d p).injective
      rw [map_zero]
      exact he.symm
    · intro hv
      have hz : (compactTangentImage d p).mkQ v = 0 :=
        (Submodule.Quotient.mk_eq_zero (compactTangentImage d p)).mpr hv
      change normalCoordinates d a (Completion.surfaceCore d p)
        (coreNormalTransport d p ((compactTangentImage d p).mkQ v)) = 0
      rw [hz, map_zero, map_zero]
  · intro E H Z _ _ _ _ _ I U p v hm hp hv
    let X : Z → AmbientTotal d := fun z =>
      ⟨Completion.surfaceCore d (p z), coreAmbientDerivative d (p z) (v z)⟩
    have ht := (G.ambientCore_smooth.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn hv
    have hX : ContMDiffOn I ((𝓡 2).prod 𝓘(ℝ,Model 4)) ∞ X U := by
      intro z hz
      apply Bundle.contMDiffWithinAt_totalSpace.mpr
      refine ⟨(G.surfaceCore_smooth.comp_contMDiffOn hp) z hz, ?_⟩
      exact (Bundle.contMDiffWithinAt_totalSpace.mp (ht z hz)).2
    have h := (the_completed_ambient_tangent_reads_the_physical_normal_coordinates_smoothly d a).comp
      hX (fun _ hz => hm hz)
    apply h.congr
    intro z _
    exact congrArg (normalCoordinates d a (Completion.surfaceCore d (p z)))
      (coreNormalTransport_mkQ d (p z) (v z))

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let C := fun p : PuncturedSource d =>
      (normalCoordinates d a (Completion.surfaceCore d p)).comp
        ((coreNormalTransport d p).toContinuousLinearMap.comp (compactTangentImage d p).mkQL)
    (∀ p ∈ goodCorePatch d a, ∀ v : TangentSpace (𝓡∂ 4) (globalProperTransform d p),
      C p v =
        normalCoordinates d a (Completion.surfaceCore d p)
          (coreNormalTransport d p ((compactTangentImage d p).mkQ v)) ∧
      normalVector d a (Completion.surfaceCore d p) (C p v) =
        coreNormalTransport d p ((compactTangentImage d p).mkQ v) ∧
      (C p v = 0 ↔ v ∈ compactTangentImage d p)) ∧
    ∀ {E H Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
      [TopologicalSpace Z] [ChartedSpace H Z] (I : ModelWithCorners ℝ E H)
      (U : Set Z) (p : Z → PuncturedSource d)
      (v : ∀ z, TangentSpace (𝓡∂ 4) (globalProperTransform d (p z))),
      MapsTo p U (goodCorePatch d a) → ContMDiffOn I (𝓡∂ 2) ∞ p U →
      ContMDiffOn I (𝓡∂ 4).tangent ∞
        (fun z => (⟨globalProperTransform d (p z), v z⟩ : TangentBundle (𝓡∂ 4) (GlobalBlowup d))) U →
      ContMDiffOn I 𝓘(ℝ,Model 2) ∞ (fun z => C (p z) (v z)) U := the_core_physical_coordinates_recover_the_normal_and_vary_smoothly

end KnotHolonomy.ProofExecution20261113.OriginalCorePhysicalNormalCoordinatesVarySmoothly
