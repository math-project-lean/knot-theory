import KnotHolonomy.ProofExecution20261113.OriginalOrderedFourCoordinatesCoverTheRelativeNormalDiskBundle
import KnotHolonomy.ProofExecution20261113.OriginalRelativeNormalDisksShareOnePositiveTubularRadius

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionNormalMetricSeam
open CompletionNativeEndNormalMetric
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open CompletionRelativeNormalMetric
open CompletionOrientedNormalFrame
open OriginalRelativeNormalDisksShareOnePositiveTubularRadius
open OriginalOrderedFourCoordinatesCoverTheRelativeNormalDiskBundle

namespace KnotHolonomy.ProofExecution20261113.OriginalRelativeTubeCarriesAdaptedNormalChartsOfOneRadius

-- The axis test is made on the source of the actual tubular map.
set_option maxHeartbeats 700000 in
private theorem axisCriterion :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  ∀ (F : NormalTotal d → Completion.Ambient d) (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞),
    EqOn T F T.source →
    (∀ x ∈ T.source, ∀ p, F x = Completion.surfaceMap d p ↔
      x = (⟨p, 0⟩ : NormalTotal d)) →
    ∀ x ∈ T.source, T x ∈ range (Completion.surfaceMap d) ↔ x.snd = 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  dsimp only
  intro F T hagree hpre x hx
  rw [hagree hx]
  constructor
  · rintro ⟨p, hp⟩
    have he := (hpre x hx p).mp hp.symm
    rw [he]
  · intro hu
    refine ⟨x.proj, ?_⟩
    apply Eq.symm
    apply (hpre x hx x.proj).mpr
    exact congrArg (fun v : CompletedNormalFiber d x.proj =>
      (⟨x.proj, v⟩ : NormalTotal d)) hu

-- Both smoothness fields are inherited from the same composition.
set_option maxHeartbeats 700000 in
private theorem adapted :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  ∀ (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (L : PartialDiffeomorph 𝓘(ℝ, Model 4) J (Model 4) (NormalTotal d) ∞),
    (∀ x ∈ T.source, T x ∈ range (Completion.surfaceMap d) ↔ x.snd = 0) →
    (∀ w ∈ L.source, (L w).snd = 0 ↔ w 2 = 0 ∧ w 3 = 0) →
    ∃ C : ASDGeometry.AdaptedNormalChart G,
      C.chart = (L.trans T).toOpenPartialHomeomorph := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  dsimp only
  intro T L ht hl
  let D := L.trans T
  have haxis : ∀ w ∈ D.source, D w ∈ range (Completion.surfaceMap d) ↔
      w 2 = 0 ∧ w 3 = 0 := by
    intro w hw
    change w ∈ L.source ∧ L w ∈ T.source at hw
    exact (ht (L w) hw.2).trans (hl w hw.1)
  let C : ASDGeometry.AdaptedNormalChart G :=
    { chart := D.toOpenPartialHomeomorph
      smooth := D.contMDiffOn_toFun
      smooth_inverse := D.contMDiffOn_invFun
      surface_iff := haxis }
  exact ⟨C, rfl⟩

-- The entire local disk lies in T.source by the strict sublevel
-- estimate. Thus composition removes no points of its prescribed domain.
set_option maxHeartbeats 700000 in
private theorem transportChart :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ (F : NormalTotal d → Completion.Ambient d) (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (r : ℝ),
    EqOn T F T.source →
    range (Completion.surfaceMap d) ⊆ T.target →
    (∀ p, T.symm (Completion.surfaceMap d p) = (⟨p, 0⟩ : NormalTotal d)) →
    (∀ x ∈ T.source, ∀ p, F x = Completion.surfaceMap d p ↔
      x = (⟨p, 0⟩ : NormalTotal d)) →
    (∀ x : NormalTotal d, q x < r ^ 2 → x ∈ T.source ∧ T.symm (F x) = x) →
    ∀ (a : Completion.Surface d) (L : PartialDiffeomorph 𝓘(ℝ, Model 4) J (Model 4) (NormalTotal d) ∞),
    (L.source = {z | ASDGeometry.baseCoordinates z ∈ (surfaceChart d a).source ∧
      ASDGeometry.normalRadius z < r} ∧
    L.target = {x | x.proj ∈ localBaseSet d a ∧ q x < r ^ 2} ∧
    (∀ z,
      let p := surfaceChart d a (ASDGeometry.baseCoordinates z)
      L z = ⟨p, normalVector d a p (ASDGeometry.normalProjection z)⟩) ∧
    (∀ z ∈ L.source, q (L z) = ASDGeometry.normalRadius z ^ 2 ∧
      ((L z).snd = 0 ↔ z 2 = 0 ∧ z 3 = 0)) ∧
    (∀ x, ASDGeometry.baseCoordinates (L.symm x) = (surfaceChart d a).symm x.proj ∧
      ASDGeometry.normalProjection (L.symm x) = normalCoordinates d a x.proj x.snd) ∧
    (∀ x ∈ L.target, ASDGeometry.normalRadius (L.symm x) ^ 2 = q x ∧
      (ASDGeometry.normalProjection (L.symm x) = 0 ↔ x.snd = 0)) ∧
    (∀ p ∈ localBaseSet d a, (⟨p, 0⟩ : NormalTotal d) ∈ L.target ∧
      ASDGeometry.normalProjection (L.symm ⟨p, 0⟩) = 0)) →
    ∃ C : ASDGeometry.AdaptedNormalChart G,
    C.chart = (L.trans T).toOpenPartialHomeomorph ∧
    C.chart.source = {w | ASDGeometry.baseCoordinates w ∈ (surfaceChart d a).source ∧
      ASDGeometry.normalRadius w < r} ∧
    C.chart.target = {y | y ∈ T.target ∧ (T.symm y).proj ∈ localBaseSet d a ∧
      q (T.symm y) < r ^ 2} ∧
    Completion.surfaceMap d a ∈ C.chart.target ∧
    (∀ w ∈ C.chart.source,
      let p := surfaceChart d a (ASDGeometry.baseCoordinates w)
      C.chart w = F (L w) ∧
      T.symm (C.chart w) = L w ∧
      T.symm (C.chart w) = ⟨p, normalVector d a p (ASDGeometry.normalProjection w)⟩ ∧
      q (T.symm (C.chart w)) = ASDGeometry.normalRadius w ^ 2 ∧
      (T.symm (C.chart w)).proj = p ∧
      (C.chart w = Completion.surfaceMap d p ↔ w 2 = 0 ∧ w 3 = 0)) ∧
    (∀ y ∈ C.chart.target,
      let x := T.symm y
      C.chart.symm y = L.symm x ∧
      ASDGeometry.baseCoordinates (C.chart.symm y) = (surfaceChart d a).symm x.proj ∧
      ASDGeometry.normalProjection (C.chart.symm y) = normalCoordinates d a x.proj x.snd ∧
      ASDGeometry.normalRadius (C.chart.symm y) ^ 2 = q x ∧
      (ASDGeometry.normalProjection (C.chart.symm y) = 0 ↔ x.snd = 0)) ∧
    (∀ p ∈ localBaseSet d a, Completion.surfaceMap d p ∈ C.chart.target ∧
      ASDGeometry.baseCoordinates (C.chart.symm (Completion.surfaceMap d p)) =
        (surfaceChart d a).symm p ∧
      ASDGeometry.normalProjection (C.chart.symm (Completion.surfaceMap d p)) = 0) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro F T r hagree himage hinv hpre hsub a L hL
  obtain ⟨hs, ht, hf, hq, hg, hqi, hz⟩ := hL
  obtain ⟨C, hC⟩ := adapted d T L (axisCriterion d F T hagree hpre)
    (fun w hw => (hq w hw).2)
  have hmem (w : Model 4) (hw : w ∈ L.source) :
      L w ∈ T.source ∧ T.symm (F (L w)) = L w := by
    have hx : L w ∈ L.target := L.toPartialEquiv.map_source hw
    rw [ht] at hx
    exact hsub _ hx.2
  have hsource : C.chart.source = L.source := by
    rw [hC]
    ext w
    change (w ∈ L.source ∧ L w ∈ T.source) ↔ w ∈ L.source
    exact ⟨fun h => h.1, fun hw => ⟨hw, (hmem w hw).1⟩⟩
  have htarget (y : Completion.Ambient d) :
      y ∈ C.chart.target ↔ y ∈ T.target ∧ T.symm y ∈ L.target := by
    rw [hC]
    rfl
  have hinverse (y : Completion.Ambient d) : C.chart.symm y = L.symm (T.symm y) := by
    rw [hC]
    rfl
  have hcenter (p : Completion.Surface d) (hp : p ∈ localBaseSet d a) :
      Completion.surfaceMap d p ∈ C.chart.target ∧
      ASDGeometry.baseCoordinates (C.chart.symm (Completion.surfaceMap d p)) =
        (surfaceChart d a).symm p ∧
      ASDGeometry.normalProjection (C.chart.symm (Completion.surfaceMap d p)) = 0 := by
    obtain ⟨hm, hn⟩ := hz p hp
    rw [htarget, hinverse, hinv]
    exact ⟨⟨himage ⟨p, rfl⟩, hm⟩, (hg ⟨p, 0⟩).1, hn⟩
  refine ⟨C, hC, hsource.trans hs, ?_, (hcenter a (localBaseSet_self d a)).1,
    ?_, ?_, hcenter⟩
  · ext y
    change y ∈ C.chart.target ↔ y ∈ T.target ∧ (T.symm y).proj ∈ localBaseSet d a ∧
      q (T.symm y) < r ^ 2
    rw [htarget]
    exact and_congr_right fun _ => Set.ext_iff.mp ht (T.symm y)
  · intro w hw
    have hwC := hw
    rw [hsource] at hw
    obtain ⟨hm, hi⟩ := hmem w hw
    have hv : C.chart w = F (L w) := by
      rw [hC]
      exact hagree hm
    have he : T.symm (C.chart w) = L w := by rw [hv, hi]
    have hp : (L w).proj = surfaceChart d a (ASDGeometry.baseCoordinates w) := by
      rw [hf]
    refine ⟨hv, he, he.trans (hf w), ?_, ?_, ?_⟩
    · rw [he]
      exact (hq w hw).1
    · rw [he]
      exact hp
    · constructor
      · intro h
        exact (C.surface_iff w hwC).mp ⟨_, h.symm⟩
      · intro h
        have hu := (hq w hw).2.mpr h
        have heq : L w = (⟨(L w).proj, 0⟩ : NormalTotal d) :=
          congrArg (fun v : CompletedNormalFiber d (L w).proj =>
            (⟨(L w).proj, v⟩ : NormalTotal d)) hu
        rw [hv]
        apply (hpre _ hm _).mpr
        exact heq.trans (congrArg (fun p => (⟨p, 0⟩ : NormalTotal d)) hp)
  · intro y hy
    have hx := ((htarget y).mp hy).2
    obtain ⟨hb, hn⟩ := hg (T.symm y)
    obtain ⟨hr, hzero⟩ := hqi _ hx
    rw [hinverse]
    exact ⟨rfl, hb, hn, hr, hzero⟩

-- Pull the union identity through the actual inverse, retaining its
-- target condition in both directions.
set_option maxHeartbeats 700000 in
private theorem family :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ (F : NormalTotal d → Completion.Ambient d) (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (r : ℝ),
    EqOn T F T.source →
    range (Completion.surfaceMap d) ⊆ T.target →
    (∀ p, T.symm (Completion.surfaceMap d p) = (⟨p, 0⟩ : NormalTotal d)) →
    (∀ x ∈ T.source, ∀ p, F x = Completion.surfaceMap d p ↔
      x = (⟨p, 0⟩ : NormalTotal d)) →
    (∀ x : NormalTotal d, q x < r ^ 2 → x ∈ T.source ∧ T.symm (F x) = x) →
    0 < r →
  ∃ L : Completion.Surface d → PartialDiffeomorph 𝓘(ℝ, Model 4) J (Model 4) (NormalTotal d) ∞,
  ∃ C : Completion.Surface d → ASDGeometry.AdaptedNormalChart G,
    (∀ a : Completion.Surface d,
      (C a).chart = ((L a).trans T).toOpenPartialHomeomorph ∧
      (C a).chart.source = {w | ASDGeometry.baseCoordinates w ∈ (surfaceChart d a).source ∧
        ASDGeometry.normalRadius w < r} ∧
      (C a).chart.target = {y | y ∈ T.target ∧ (T.symm y).proj ∈ localBaseSet d a ∧
        q (T.symm y) < r ^ 2} ∧
      Completion.surfaceMap d a ∈ (C a).chart.target ∧
      (∀ w ∈ (C a).chart.source,
        let p := surfaceChart d a (ASDGeometry.baseCoordinates w)
        (C a).chart w = F ((L a) w) ∧
        T.symm ((C a).chart w) = (L a) w ∧
        T.symm ((C a).chart w) = ⟨p, normalVector d a p (ASDGeometry.normalProjection w)⟩ ∧
        q (T.symm ((C a).chart w)) = ASDGeometry.normalRadius w ^ 2 ∧
        (T.symm ((C a).chart w)).proj = p ∧
        ((C a).chart w = Completion.surfaceMap d p ↔ w 2 = 0 ∧ w 3 = 0)) ∧
      (∀ y ∈ (C a).chart.target,
        let x := T.symm y
        (C a).chart.symm y = (L a).symm x ∧
        ASDGeometry.baseCoordinates ((C a).chart.symm y) = (surfaceChart d a).symm x.proj ∧
        ASDGeometry.normalProjection ((C a).chart.symm y) = normalCoordinates d a x.proj x.snd ∧
        ASDGeometry.normalRadius ((C a).chart.symm y) ^ 2 = q x ∧
        (ASDGeometry.normalProjection ((C a).chart.symm y) = 0 ↔ x.snd = 0)) ∧
      (∀ p ∈ localBaseSet d a, Completion.surfaceMap d p ∈ (C a).chart.target ∧
        ASDGeometry.baseCoordinates ((C a).chart.symm (Completion.surfaceMap d p)) =
          (surfaceChart d a).symm p ∧
        ASDGeometry.normalProjection ((C a).chart.symm (Completion.surfaceMap d p)) = 0)) ∧
    (⋃ a, (C a).chart.target) = {y | y ∈ T.target ∧ q (T.symm y) < r ^ 2} := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro F T r hagree himage hinv hpre hsub hr
  obtain ⟨L, hL, hcover⟩ := ordered_four_coordinates_cover_the_relative_normal_disk_bundle d r hr
  choose C hC using fun a =>
    transportChart d F T r hagree himage hinv hpre hsub a (L a) (hL a)
  have htarget (a : Completion.Surface d) (y : Completion.Ambient d) :
      y ∈ (C a).chart.target ↔ y ∈ T.target ∧ T.symm y ∈ (L a).target := by
    rw [(hC a).1]
    rfl
  refine ⟨L, C, hC, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hy
    obtain ⟨ht, hx⟩ := (htarget a y).mp ha
    have hm : T.symm y ∈ ⋃ b, (L b).target := Set.mem_iUnion.mpr ⟨a, hx⟩
    rw [hcover] at hm
    exact ⟨ht, hm⟩
  · intro hy
    have hx : T.symm y ∈ ⋃ a, (L a).target := by
      rw [hcover]
      exact hy.2
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨a, (htarget a y).mpr ⟨hy.1, ha⟩⟩

-- Keep all the end-disk identifications, the vertical derivative,
-- and the projection from the very same tubular inverse.
set_option maxHeartbeats 700000 in
theorem relative_tube_carries_adapted_normal_charts_of_one_radius :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  let τ : Completion.Surface d → ℝ := normalCutoff d
  let projBase : NormalTotal d → Completion.Surface d := TotalSpace.proj
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ContMDiff J 𝓘(ℝ, ℝ) ∞ q ∧
  Continuous q ∧
  (∀ x, 0 ≤ q x) ∧
  (∀ x, q x = 0 ↔ x.snd = 0) ∧
  (∀ x, 0 < q x ↔ x.snd ≠ 0) ∧
  (∀ p (u : CompletedNormalFiber d p) (t : ℝ),
    q ⟨p, t • u⟩ = t ^ 2 * q ⟨p, u⟩) ∧
  (∀ (e : Bool) (t : Circle × Completion.SeamTime d),
    normalCutoff d (seamSurface d e t) = 1 → ∀ v : Model 2,
    q ⟨seamSurface d e t, seamNormalFrame d e t v⟩ = ‖v‖ ^ 2) ∧
  (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
    q ⟨endSurface d e p, endNormalFrame d e p v⟩ = ‖v‖ ^ 2) ∧
  ∃ F : NormalTotal d → Completion.Ambient d,
    (∀ p, F (z p) = Completion.surfaceMap d p) ∧
    (∀ p, ∀ᶠ x in 𝓝 (z p), ContMDiffAt J (𝓡 4) ∞ F x) ∧
    (∀ (p a : Completion.Surface d) (hp : p ∈ localBaseSet d a),
      let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d a p hp).symm v⟩
      fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 =
        ContinuousLinearMap.id ℝ (Model 2)) ∧
    (∀ (e : Bool) (t : Circle × Completion.SeamTime d),
      τ (seamSurface d e t) = 1 → ∀ v : Model 2,
      F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ = seamDiskMap d e t v) ∧
    (∃ U : Set (Completion.Surface d),
      IsOpen U ∧ closedEnds d ⊆ U ∧ U ⊆ seamDomain d ∧
      (∀ p ∈ U, τ p = 1) ∧
      ∀ (e : Bool) (t : Circle × Completion.SeamTime d), seamSurface d e t ∈ U →
        ∀ v : Model 2, F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ =
          seamDiskMap d e t v) ∧
    (∀ p, IsLocalDiffeomorphAt J (𝓡 4) ∞ F (z p)) ∧
    ∃ T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞,
      range z ⊆ T.source ∧
      EqOn T F T.source ∧
      T.target = F '' T.source ∧
      range (Completion.surfaceMap d) ⊆ T.target ∧
      (∀ p, T.symm (Completion.surfaceMap d p) = z p) ∧
      (∀ x ∈ T.source, T.symm (F x) = x) ∧
      (∀ y ∈ T.target, F (T.symm y) = y) ∧
      (∀ x ∈ T.source, ∀ p, F x = Completion.surfaceMap d p ↔ x = z p) ∧
      ContMDiffOn (𝓡 4) (𝓡 2) ∞ (projBase ∘ T.symm) T.target ∧
      (∀ p, (projBase ∘ T.symm) (Completion.surfaceMap d p) = p) ∧
      (∀ x ∈ T.source, (projBase ∘ T.symm) (F x) = projBase x) ∧
      (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
        ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
        let x : NormalTotal d := ⟨endSurface d e p, endNormalFrame d e p v⟩
        x ∈ T.source ∧ F x = endDiskMap d e p v ∧ endDiskMap d e p v ∈ T.target ∧
          T.symm (endDiskMap d e p v) = x ∧
          (projBase ∘ T.symm) (endDiskMap d e p v) = endSurface d e p) ∧
      ∃ r : ℝ, 0 < r ∧
        (∀ e : Bool, r < tubeRadius (ASDGeometry.endKnot (K := K) e)) ∧
        (∀ x : NormalTotal d, q x < r ^ 2 → x ∈ T.source ∧ T.symm (F x) = x) ∧
        ∃ L : Completion.Surface d → PartialDiffeomorph 𝓘(ℝ, Model 4) J (Model 4) (NormalTotal d) ∞,
        ∃ C : Completion.Surface d → ASDGeometry.AdaptedNormalChart G,
          (∀ a : Completion.Surface d,
            (C a).chart = ((L a).trans T).toOpenPartialHomeomorph ∧
            (C a).chart.source = {w | ASDGeometry.baseCoordinates w ∈ (surfaceChart d a).source ∧
              ASDGeometry.normalRadius w < r} ∧
            (C a).chart.target = {y | y ∈ T.target ∧ (T.symm y).proj ∈ localBaseSet d a ∧
              q (T.symm y) < r ^ 2} ∧
            Completion.surfaceMap d a ∈ (C a).chart.target ∧
            (∀ w ∈ (C a).chart.source,
              let p := surfaceChart d a (ASDGeometry.baseCoordinates w)
              (C a).chart w = F ((L a) w) ∧
              T.symm ((C a).chart w) = (L a) w ∧
              T.symm ((C a).chart w) = ⟨p, normalVector d a p (ASDGeometry.normalProjection w)⟩ ∧
              q (T.symm ((C a).chart w)) = ASDGeometry.normalRadius w ^ 2 ∧
              (T.symm ((C a).chart w)).proj = p ∧
              ((C a).chart w = Completion.surfaceMap d p ↔ w 2 = 0 ∧ w 3 = 0)) ∧
            (∀ y ∈ (C a).chart.target,
              let x := T.symm y
              (C a).chart.symm y = (L a).symm x ∧
              ASDGeometry.baseCoordinates ((C a).chart.symm y) = (surfaceChart d a).symm x.proj ∧
              ASDGeometry.normalProjection ((C a).chart.symm y) = normalCoordinates d a x.proj x.snd ∧
              ASDGeometry.normalRadius ((C a).chart.symm y) ^ 2 = q x ∧
              (ASDGeometry.normalProjection ((C a).chart.symm y) = 0 ↔ x.snd = 0)) ∧
            (∀ p ∈ localBaseSet d a, Completion.surfaceMap d p ∈ (C a).chart.target ∧
              ASDGeometry.baseCoordinates ((C a).chart.symm (Completion.surfaceMap d p)) =
                (surfaceChart d a).symm p ∧
              ASDGeometry.normalProjection ((C a).chart.symm (Completion.surfaceMap d p)) = 0)) ∧
          (⋃ a, (C a).chart.target) = {y | y ∈ T.target ∧ q (T.symm y) < r ^ 2} := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  obtain ⟨hs, hc, hn, hzero, hp, hscale, hseam, hend,
    F, haxis, hnear, hnormal, hfixed, hU, hlocal, T, hz, hagree,
    htarget, himage, hinv, hleft, hright, hpre, hsmooth, hbase, hrecover,
    hnative, r, hr, hends, hsub⟩ :=
      relative_normal_disks_share_one_positive_tubular_radius d
  have hcharts := family d F T r hagree himage hinv hpre hsub hr
  exact ⟨hs, hc, hn, hzero, hp, hscale, hseam, hend,
    F, haxis, hnear, hnormal, hfixed, hU, hlocal, T, hz, hagree,
    htarget, himage, hinv, hleft, hright, hpre, hsmooth, hbase, hrecover,
    hnative, r, hr, hends, hsub, hcharts⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  let τ : Completion.Surface d → ℝ := normalCutoff d
  let projBase : NormalTotal d → Completion.Surface d := TotalSpace.proj
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ContMDiff J 𝓘(ℝ, ℝ) ∞ q ∧
  Continuous q ∧
  (∀ x, 0 ≤ q x) ∧
  (∀ x, q x = 0 ↔ x.snd = 0) ∧
  (∀ x, 0 < q x ↔ x.snd ≠ 0) ∧
  (∀ p (u : CompletedNormalFiber d p) (t : ℝ),
    q ⟨p, t • u⟩ = t ^ 2 * q ⟨p, u⟩) ∧
  (∀ (e : Bool) (t : Circle × Completion.SeamTime d),
    normalCutoff d (seamSurface d e t) = 1 → ∀ v : Model 2,
    q ⟨seamSurface d e t, seamNormalFrame d e t v⟩ = ‖v‖ ^ 2) ∧
  (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
    q ⟨endSurface d e p, endNormalFrame d e p v⟩ = ‖v‖ ^ 2) ∧
  ∃ F : NormalTotal d → Completion.Ambient d,
    (∀ p, F (z p) = Completion.surfaceMap d p) ∧
    (∀ p, ∀ᶠ x in 𝓝 (z p), ContMDiffAt J (𝓡 4) ∞ F x) ∧
    (∀ (p a : Completion.Surface d) (hp : p ∈ localBaseSet d a),
      let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d a p hp).symm v⟩
      fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 =
        ContinuousLinearMap.id ℝ (Model 2)) ∧
    (∀ (e : Bool) (t : Circle × Completion.SeamTime d),
      τ (seamSurface d e t) = 1 → ∀ v : Model 2,
      F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ = seamDiskMap d e t v) ∧
    (∃ U : Set (Completion.Surface d),
      IsOpen U ∧ closedEnds d ⊆ U ∧ U ⊆ seamDomain d ∧
      (∀ p ∈ U, τ p = 1) ∧
      ∀ (e : Bool) (t : Circle × Completion.SeamTime d), seamSurface d e t ∈ U →
        ∀ v : Model 2, F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ =
          seamDiskMap d e t v) ∧
    (∀ p, IsLocalDiffeomorphAt J (𝓡 4) ∞ F (z p)) ∧
    ∃ T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞,
      range z ⊆ T.source ∧
      EqOn T F T.source ∧
      T.target = F '' T.source ∧
      range (Completion.surfaceMap d) ⊆ T.target ∧
      (∀ p, T.symm (Completion.surfaceMap d p) = z p) ∧
      (∀ x ∈ T.source, T.symm (F x) = x) ∧
      (∀ y ∈ T.target, F (T.symm y) = y) ∧
      (∀ x ∈ T.source, ∀ p, F x = Completion.surfaceMap d p ↔ x = z p) ∧
      ContMDiffOn (𝓡 4) (𝓡 2) ∞ (projBase ∘ T.symm) T.target ∧
      (∀ p, (projBase ∘ T.symm) (Completion.surfaceMap d p) = p) ∧
      (∀ x ∈ T.source, (projBase ∘ T.symm) (F x) = projBase x) ∧
      (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
        ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
        let x : NormalTotal d := ⟨endSurface d e p, endNormalFrame d e p v⟩
        x ∈ T.source ∧ F x = endDiskMap d e p v ∧ endDiskMap d e p v ∈ T.target ∧
          T.symm (endDiskMap d e p v) = x ∧
          (projBase ∘ T.symm) (endDiskMap d e p v) = endSurface d e p) ∧
      ∃ r : ℝ, 0 < r ∧
        (∀ e : Bool, r < tubeRadius (ASDGeometry.endKnot (K := K) e)) ∧
        (∀ x : NormalTotal d, q x < r ^ 2 → x ∈ T.source ∧ T.symm (F x) = x) ∧
        ∃ L : Completion.Surface d → PartialDiffeomorph 𝓘(ℝ, Model 4) J (Model 4) (NormalTotal d) ∞,
        ∃ C : Completion.Surface d → ASDGeometry.AdaptedNormalChart G,
          (∀ a : Completion.Surface d,
            (C a).chart = ((L a).trans T).toOpenPartialHomeomorph ∧
            (C a).chart.source = {w | ASDGeometry.baseCoordinates w ∈ (surfaceChart d a).source ∧
              ASDGeometry.normalRadius w < r} ∧
            (C a).chart.target = {y | y ∈ T.target ∧ (T.symm y).proj ∈ localBaseSet d a ∧
              q (T.symm y) < r ^ 2} ∧
            Completion.surfaceMap d a ∈ (C a).chart.target ∧
            (∀ w ∈ (C a).chart.source,
              let p := surfaceChart d a (ASDGeometry.baseCoordinates w)
              (C a).chart w = F ((L a) w) ∧
              T.symm ((C a).chart w) = (L a) w ∧
              T.symm ((C a).chart w) = ⟨p, normalVector d a p (ASDGeometry.normalProjection w)⟩ ∧
              q (T.symm ((C a).chart w)) = ASDGeometry.normalRadius w ^ 2 ∧
              (T.symm ((C a).chart w)).proj = p ∧
              ((C a).chart w = Completion.surfaceMap d p ↔ w 2 = 0 ∧ w 3 = 0)) ∧
            (∀ y ∈ (C a).chart.target,
              let x := T.symm y
              (C a).chart.symm y = (L a).symm x ∧
              ASDGeometry.baseCoordinates ((C a).chart.symm y) = (surfaceChart d a).symm x.proj ∧
              ASDGeometry.normalProjection ((C a).chart.symm y) = normalCoordinates d a x.proj x.snd ∧
              ASDGeometry.normalRadius ((C a).chart.symm y) ^ 2 = q x ∧
              (ASDGeometry.normalProjection ((C a).chart.symm y) = 0 ↔ x.snd = 0)) ∧
            (∀ p ∈ localBaseSet d a, Completion.surfaceMap d p ∈ (C a).chart.target ∧
              ASDGeometry.baseCoordinates ((C a).chart.symm (Completion.surfaceMap d p)) =
                (surfaceChart d a).symm p ∧
              ASDGeometry.normalProjection ((C a).chart.symm (Completion.surfaceMap d p)) = 0)) ∧
          (⋃ a, (C a).chart.target) = {y | y ∈ T.target ∧ q (T.symm y) < r ^ 2} := relative_tube_carries_adapted_normal_charts_of_one_radius

end KnotHolonomy.ProofExecution20261113.OriginalRelativeTubeCarriesAdaptedNormalChartsOfOneRadius
