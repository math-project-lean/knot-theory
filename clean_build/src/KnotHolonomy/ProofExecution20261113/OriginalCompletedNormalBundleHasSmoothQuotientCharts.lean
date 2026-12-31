import KnotHolonomy.ProofExecution20261113.OriginalSeamParametersCarryTheirOrderedNormalDisk

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle

namespace KnotHolonomy.ProofExecution20261113.OriginalCompletedNormalBundleHasSmoothQuotientCharts

-- The given bundle has the range of the quotient charts for its atlas.
-- Thus both quantified atlas elements in the smoothness condition reduce
-- to transitions of the fixed, rank-two immersion charts.
private theorem smoothBundle :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  ContMDiffVectorBundle ∞ (Model 2) (CompletedNormalFiber d) (𝓡 2) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  constructor
  intro e e' he he'
  obtain ⟨a, rfl⟩ := (show e ∈ Set.range (quotientTrivialization d) from
    MemTrivializationAtlas.out (e := e))
  obtain ⟨b, rfl⟩ := (show e' ∈ Set.range (quotientTrivialization d) from
    MemTrivializationAtlas.out (e := e'))
  exact actualCoordChange_smoothOn d a b

-- A single chart contains both points of any pair in the same fiber.
-- We only use its continuity at these two points. Its extension away
-- from its source need not be continuous.
private theorem sameFiberSeparation {K : Representative} (d : ImmersedDisk K)
    (x y : NormalTotal d) (hne : x ≠ y) (heq : x.proj = y.proj) :
    Disjoint (𝓝 x) (𝓝 y) := by
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let := G.surfaceT2
  let e := (quotientTrivialization d x.proj).toOpenPartialHomeomorph
  have hx : x ∈ e.source := localBaseSet_self d x.proj
  have hy : y ∈ e.source := by
    change y.proj ∈ localBaseSet d x.proj
    rw [← heq]
    exact localBaseSet_self d x.proj
  have hne' : e x ≠ e y := fun h => hne (e.injOn hx hy h)
  exact (e.continuousAt hx).tendsto.disjoint
    (disjoint_nhds_nhds.mpr hne') (e.continuousAt hy).tendsto

private theorem totalHausdorff {K : Representative} (d : ImmersedDisk K) :
    T2Space (NormalTotal d) := by
  let G := CompletionGeometryAssembly.geometryData d
  let := G.surfaceT2
  apply t2Space_iff_disjoint_nhds.mpr
  intro x y hne
  by_cases heq : x.proj = y.proj
  · exact sameFiberSeparation d x y hne heq
  · have h := normalTotal_proj_continuous d
    exact (h.continuousAt (x := x)).tendsto.disjoint
      (disjoint_nhds_nhds.mpr heq) (h.continuousAt (x := y)).tendsto

-- Both maps use the charted space on the original quotient topology.
private theorem projectionAndSection :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  ContMDiff J (𝓡 2) ∞ (TotalSpace.proj : NormalTotal d → Completion.Surface d) ∧
    ContMDiff (𝓡 2) J ∞ z ∧
    (∀ p, (z p).proj = p) ∧
    Function.Injective z := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  refine ⟨Bundle.contMDiff_proj (CompletedNormalFiber d),
    Bundle.contMDiff_zeroSection ℝ (CompletedNormalFiber d), fun _ => rfl, ?_⟩
  intro p q hpq
  exact congrArg (TotalSpace.proj : NormalTotal d → Completion.Surface d) hpq

-- Record the underlying fiber isomorphism in both directions, with the
-- same membership proof on the two sides. This also tracks the value of
-- the open partial homeomorphism at zero in each fiber.
private theorem quotientChartValues :
    ∀ {K : Representative} (d : ImmersedDisk K) (a p : Completion.Surface d)
      (hp : p ∈ localBaseSet d a),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let e := quotientTrivialization d a
  let L := localFiberEquiv d a p hp
  (∀ q : CompletedNormalFiber d p,
    e (⟨p, q⟩ : NormalTotal d) = (p, L q)) ∧
  (∀ v : Model 2,
    e.toOpenPartialHomeomorph.symm (p, v) = (⟨p, L.symm v⟩ : NormalTotal d)) ∧
  e (⟨p, 0⟩ : NormalTotal d) = (p, 0) ∧
  e.toOpenPartialHomeomorph.symm (p, 0) = (⟨p, 0⟩ : NormalTotal d) := by
  intro K d a p hp
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let e := quotientTrivialization d a
  let L := localFiberEquiv d a p hp
  have hf : ∀ q : CompletedNormalFiber d p,
      e (⟨p, q⟩ : NormalTotal d) = (p, L q) :=
    quotientTrivialization_fiber d a p hp
  have hi : ∀ v : Model 2,
      e.toOpenPartialHomeomorph.symm (p, v) = (⟨p, L.symm v⟩ : NormalTotal d) := by
    intro v
    exact localLiftTotal_quotient d a p hp v
  refine ⟨hf, hi, ?_, ?_⟩
  · change e (⟨p, 0⟩ : NormalTotal d) = (p, 0)
    rw [hf, map_zero]
  · change e.toOpenPartialHomeomorph.symm (p, 0) = (⟨p, 0⟩ : NormalTotal d)
    rw [hi, map_zero]

private theorem quotientChartSmooth :
    ∀ {K : Representative} (d : ImmersedDisk K) (a : Completion.Surface d),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let e := quotientTrivialization d a
  ContMDiffOn J J ∞ e e.source ∧
    ContMDiffOn J J ∞ e.toOpenPartialHomeomorph.symm e.target ∧
    (∀ x : NormalTotal d, x.proj ∈ localBaseSet d a →
      ContMDiffAt J 𝓘(ℝ, Model 2) ∞
        (fun y : NormalTotal d => localQuotientCoordinate d a y.proj y.snd) x) ∧
    (∀ p ∈ localBaseSet d a, ∀ v : Model 2,
      ContMDiffAt J J ∞ e.toOpenPartialHomeomorph.symm (p, v)) := by
  intro K d a
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let := smoothBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let e := quotientTrivialization d a
  let : MemTrivializationAtlas e := quotientTrivialization_memAtlas d a
  have hf : ContMDiffOn J J ∞ e e.source :=
    Bundle.Trivialization.contMDiffOn (IB := 𝓡 2) e
  have hi : ContMDiffOn J J ∞ e.toOpenPartialHomeomorph.symm e.target :=
    Bundle.Trivialization.contMDiffOn_symm (IB := 𝓡 2) e
  refine ⟨hf, hi, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ e.source := e.mem_source.mpr hx
    have h : ContMDiffAt J J ∞ e x := hf.contMDiffAt (e.open_source.mem_nhds hx')
    exact h.snd
  · intro p hp v
    have hp' : (p, v) ∈ e.target := e.mem_target.mpr hp
    exact hi.contMDiffAt (e.open_target.mem_nhds hp')

-- The model on the total space and the model on the chart image have
-- the same product expression. Their charted spaces are respectively
-- those of the quotient bundle and the ordinary product.
theorem the_completed_normal_bundle_has_smooth_quotient_charts :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  ContMDiffVectorBundle ∞ (Model 2) (CompletedNormalFiber d) (𝓡 2) ∧
  T2Space (NormalTotal d) ∧
  ContMDiff J (𝓡 2) ∞ (TotalSpace.proj : NormalTotal d → Completion.Surface d) ∧
  ContMDiff (𝓡 2) J ∞ z ∧
  (∀ p, (z p).proj = p) ∧
  Function.Injective z ∧
  ∀ a : Completion.Surface d,
    let e := quotientTrivialization d a
    e.baseSet = localBaseSet d a ∧
    IsOpen (localBaseSet d a) ∧
    a ∈ localBaseSet d a ∧
    e.source = {x : NormalTotal d | x.proj ∈ localBaseSet d a} ∧
    e.target = localBaseSet d a ×ˢ (Set.univ : Set (Model 2)) ∧
    ContMDiffOn J J ∞ e e.source ∧
    ContMDiffOn J J ∞ e.toOpenPartialHomeomorph.symm e.target ∧
    (∀ x : NormalTotal d, e x = (x.proj, localQuotientCoordinate d a x.proj x.snd)) ∧
    (∀ x : NormalTotal d, x.proj ∈ localBaseSet d a →
      ContMDiffAt J 𝓘(ℝ, Model 2) ∞
        (fun y : NormalTotal d => localQuotientCoordinate d a y.proj y.snd) x) ∧
    (∀ p ∈ localBaseSet d a, ∀ v : Model 2,
      ContMDiffAt J J ∞ e.toOpenPartialHomeomorph.symm (p, v)) ∧
    ∀ (p : Completion.Surface d) (hp : p ∈ localBaseSet d a),
      let L := localFiberEquiv d a p hp
      (∀ q : CompletedNormalFiber d p,
        e (⟨p, q⟩ : NormalTotal d) = (p, L q)) ∧
      (∀ v : Model 2,
        e.toOpenPartialHomeomorph.symm (p, v) = (⟨p, L.symm v⟩ : NormalTotal d)) ∧
      e (z p) = (p, 0) ∧
      e.toOpenPartialHomeomorph.symm (p, 0) = z p := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  obtain ⟨hproj, hz, hleft, hinj⟩ := projectionAndSection d
  refine ⟨smoothBundle d, totalHausdorff d, hproj, hz, hleft, hinj, ?_⟩
  intro a
  obtain ⟨hf, hi, hc, hv⟩ := quotientChartSmooth d a
  exact ⟨quotientTrivialization_baseSet d a, localBaseSet_isOpen d a,
    localBaseSet_self d a, rfl, rfl, hf, hi, fun _ => rfl, hc, hv,
    quotientChartValues d a⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  ContMDiffVectorBundle ∞ (Model 2) (CompletedNormalFiber d) (𝓡 2) ∧
  T2Space (NormalTotal d) ∧
  ContMDiff J (𝓡 2) ∞ (TotalSpace.proj : NormalTotal d → Completion.Surface d) ∧
  ContMDiff (𝓡 2) J ∞ z ∧
  (∀ p, (z p).proj = p) ∧
  Function.Injective z ∧
  ∀ a : Completion.Surface d,
    let e := quotientTrivialization d a
    e.baseSet = localBaseSet d a ∧
    IsOpen (localBaseSet d a) ∧
    a ∈ localBaseSet d a ∧
    e.source = {x : NormalTotal d | x.proj ∈ localBaseSet d a} ∧
    e.target = localBaseSet d a ×ˢ (Set.univ : Set (Model 2)) ∧
    ContMDiffOn J J ∞ e e.source ∧
    ContMDiffOn J J ∞ e.toOpenPartialHomeomorph.symm e.target ∧
    (∀ x : NormalTotal d, e x = (x.proj, localQuotientCoordinate d a x.proj x.snd)) ∧
    (∀ x : NormalTotal d, x.proj ∈ localBaseSet d a →
      ContMDiffAt J 𝓘(ℝ, Model 2) ∞
        (fun y : NormalTotal d => localQuotientCoordinate d a y.proj y.snd) x) ∧
    (∀ p ∈ localBaseSet d a, ∀ v : Model 2,
      ContMDiffAt J J ∞ e.toOpenPartialHomeomorph.symm (p, v)) ∧
    ∀ (p : Completion.Surface d) (hp : p ∈ localBaseSet d a),
      let L := localFiberEquiv d a p hp
      (∀ q : CompletedNormalFiber d p,
        e (⟨p, q⟩ : NormalTotal d) = (p, L q)) ∧
      (∀ v : Model 2,
        e.toOpenPartialHomeomorph.symm (p, v) = (⟨p, L.symm v⟩ : NormalTotal d)) ∧
      e (z p) = (p, 0) ∧
      e.toOpenPartialHomeomorph.symm (p, 0) = z p := the_completed_normal_bundle_has_smooth_quotient_charts

end KnotHolonomy.ProofExecution20261113.OriginalCompletedNormalBundleHasSmoothQuotientCharts
