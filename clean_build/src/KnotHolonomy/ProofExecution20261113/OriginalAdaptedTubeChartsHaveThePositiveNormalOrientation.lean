import KnotHolonomy.ProofExecution20261113.OriginalVerticalNormalizationDeterminesTheChartNormalFrame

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
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionRelativeNormalMetric CompletionOrientedNormalFrame
open OriginalVerticalNormalizationDeterminesTheChartNormalFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalAdaptedTubeChartsHaveThePositiveNormalOrientation

-- Read the two coordinate blocks directly.  The inclusion changes only
-- the final two components and the projection reads them in order.
set_option maxHeartbeats 400000 in
private theorem inclusionComponents (v : Model 2) :
    ASDGeometry.normalInclusion v 0 = 0 ∧
    ASDGeometry.normalInclusion v 1 = 0 ∧
    ASDGeometry.normalInclusion v 2 = v 0 ∧
    ASDGeometry.normalInclusion v 3 = v 1 := by
  simp [ASDGeometry.normalInclusion, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]

set_option maxHeartbeats 400000 in
private theorem projectionComponents (z : Model 4) :
    ASDGeometry.normalProjection z 0 = z 2 ∧
    ASDGeometry.normalProjection z 1 = z 3 := by
  simp [ASDGeometry.normalProjection, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]

set_option maxHeartbeats 400000 in
private theorem translateBase (w : Model 4) (v : Model 2) :
    ASDGeometry.baseCoordinates (w + ASDGeometry.normalInclusion v) =
      ASDGeometry.baseCoordinates w := by
  have h := inclusionComponents v
  simp [ASDGeometry.baseCoordinates, h.1, h.2.1]

set_option maxHeartbeats 400000 in
private theorem translateNormal (w : Model 4)
    (hw : ASDGeometry.normalProjection w = 0) (v : Model 2) :
    ASDGeometry.normalProjection (w + ASDGeometry.normalInclusion v) = v := by
  have hinv : ASDGeometry.normalProjection (ASDGeometry.normalInclusion v) = v := by
    have hi := inclusionComponents v
    have hp := projectionComponents (ASDGeometry.normalInclusion v)
    ext i
    fin_cases i
    · exact hp.1.trans hi.2.2.1
    · exact hp.2.trans hi.2.2.2
  rw [map_add, hw, zero_add, hinv]

-- The source is open, so the whole germ of the translated normal
-- plane lies in the chart at an axis point.  No numerical choice of a
-- smaller radius or change of chart is needed.
set_option maxHeartbeats 400000 in
private theorem translatedSource (S : Set (Model 4)) (hS : IsOpen S)
    (w : Model 4) (hw : w ∈ S) :
    ∀ᶠ v : Model 2 in 𝓝 0, w + ASDGeometry.normalInclusion v ∈ S := by
  have hc : Continuous (fun v : Model 2 => w + ASDGeometry.normalInclusion v) :=
    continuous_const.add ASDGeometry.normalInclusion.continuous
  have h0 : w + ASDGeometry.normalInclusion 0 ∈ S := by
    rw [map_zero, add_zero]
    exact hw
  exact (hc.continuousAt (x := 0)).eventually (hS.eventually_mem h0)

-- At a surface point it is the adapted chart condition that fixes
-- the last two components.  This does not assume a formula for the
-- inverse chart in the bundle coordinates.
set_option maxHeartbeats 600000 in
private theorem axisNormal :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (C : ASDGeometry.AdaptedNormalChart G) (p : Completion.Surface d),
    Completion.surfaceMap d p ∈ C.chart.target →
    ASDGeometry.normalProjection (C.chart.symm (Completion.surfaceMap d p)) = 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro C p hy
  let w := C.chart.symm (Completion.surfaceMap d p)
  have hw : w ∈ C.chart.source := C.chart.map_target hy
  have hsurface : C.chart w ∈ range (Completion.surfaceMap d) :=
    ⟨p, (C.chart.right_inv hy).symm⟩
  obtain ⟨h₂, h₃⟩ := (C.surface_iff w hw).mp hsurface
  have hπ := projectionComponents w
  ext i
  fin_cases i
  · exact hπ.1.trans h₂
  · exact hπ.2.trans h₃

-- Projecting the given value of T.symm in the chart identifies the
-- surface point.  The base window then allows the inverse surface
-- chart to be applied at the actual base coordinates.
set_option maxHeartbeats 700000 in
private theorem axisBase :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (a p : Completion.Surface d) (w : Model 4)
    (W : Set (Model 2)), W ⊆ (surfaceChart d a).source →
    ASDGeometry.baseCoordinates w ∈ W →
    (⟨p, 0⟩ : NormalTotal d) =
      (⟨surfaceChart d a (ASDGeometry.baseCoordinates w),
        normalVector d a (surfaceChart d a (ASDGeometry.baseCoordinates w))
          (ASDGeometry.normalProjection w)⟩ : NormalTotal d) →
    p ∈ localBaseSet d a ∧
    surfaceChart d a (ASDGeometry.baseCoordinates w) = p ∧
    ASDGeometry.baseCoordinates w = (surfaceChart d a).symm p := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro a p w W hW hw he
  have hx := hW hw
  have hb : surfaceChart d a (ASDGeometry.baseCoordinates w) = p :=
    congrArg (fun x : NormalTotal d => x.proj) he.symm
  refine ⟨?_, hb, ?_⟩
  · rw [← (surfaceChart_spec d a).1, ← hb]
    exact (surfaceChart d a).map_source hx
  · rw [← hb]
    exact ((surfaceChart d a).left_inv hx).symm

-- Separate the application of F from the change of the dependent
-- base point in the total space.  All inputs of this identity already
-- come from one tubular chart.
set_option maxHeartbeats 800000 in
private theorem translateFibre :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (a p : Completion.Surface d) (w : Model 4) (v : Model 2),
    surfaceChart d a (ASDGeometry.baseCoordinates w) = p →
    ASDGeometry.normalProjection w = 0 →
    let z := w + ASDGeometry.normalInclusion v
    let p' := surfaceChart d a (ASDGeometry.baseCoordinates z)
    (⟨p', normalVector d a p' (ASDGeometry.normalProjection z)⟩ : NormalTotal d) =
      (⟨p, normalVector d a p v⟩ : NormalTotal d) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro a p w v hb hπ
  rw [translateBase w v, hb, translateNormal w hπ v]

-- Recover F on source points by applying the right inverse identity
-- only where the chart lands in T.target.
set_option maxHeartbeats 900000 in
private theorem chartValue :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (a : Completion.Surface d) (C : ASDGeometry.AdaptedNormalChart G),
    (∀ y ∈ T.target, F (T.symm y) = y) →
    C.chart.target ⊆ T.target →
    (∀ w ∈ C.chart.source,
      let p := surfaceChart d a (ASDGeometry.baseCoordinates w)
      T.symm (C.chart w) = ⟨p, normalVector d a p (ASDGeometry.normalProjection w)⟩) →
    ∀ w ∈ C.chart.source,
      let p := surfaceChart d a (ASDGeometry.baseCoordinates w)
      C.chart w = F ⟨p, normalVector d a p (ASDGeometry.normalProjection w)⟩ := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  dsimp only
  intro F T a C hright htarget hforward w hw
  have h := hright (C.chart w) (htarget (C.chart.map_source hw))
  exact h.symm.trans (congrArg F (hforward w hw))

-- The zero section and the translated plane use the same T and F.
-- The output supplies the germ at every surface point of this chart.
set_option maxHeartbeats 900000 in
private theorem centreAndGerm :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (s : ℝ) (W : Set (Model 2)) (a : Completion.Surface d) (C : ASDGeometry.AdaptedNormalChart G),
    (∀ p, T.symm (Completion.surfaceMap d p) = (⟨p, 0⟩ : NormalTotal d)) →
    (∀ y ∈ T.target, F (T.symm y) = y) →
    W ⊆ (surfaceChart d a).source →
    C.chart.source = {w | ASDGeometry.baseCoordinates w ∈ W ∧ ASDGeometry.normalRadius w < s} →
    C.chart.target = {y | y ∈ T.target ∧ (T.symm y).proj ∈ localBaseSet d a ∧
      (surfaceChart d a).symm (T.symm y).proj ∈ W ∧ q (T.symm y) < s ^ 2} →
    (∀ w ∈ C.chart.source,
      let p := surfaceChart d a (ASDGeometry.baseCoordinates w)
      T.symm (C.chart w) = ⟨p, normalVector d a p (ASDGeometry.normalProjection w)⟩) →
    ∀ p : Completion.Surface d, Completion.surfaceMap d p ∈ C.chart.target →
      let w := C.chart.symm (Completion.surfaceMap d p)
      p ∈ localBaseSet d a ∧
      ASDGeometry.baseCoordinates w = (surfaceChart d a).symm p ∧
      ASDGeometry.normalProjection w = 0 ∧
      F ⟨p, 0⟩ = Completion.surfaceMap d p ∧
      (∀ᶠ v : Model 2 in 𝓝 0, C.chart (w + ASDGeometry.normalInclusion v) =
        F ⟨p, normalVector d a p v⟩) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro F T s W a C hzero hright hW hsource htarget hforward p hy
  let w := C.chart.symm (Completion.surfaceMap d p)
  have hw : w ∈ C.chart.source := C.chart.map_target hy
  have hw' := hw
  rw [hsource] at hw'
  have hbase : ASDGeometry.baseCoordinates w ∈ W := hw'.1
  have hid : (⟨p, 0⟩ : NormalTotal d) = T.symm (C.chart w) :=
    (hzero p).symm.trans (congrArg T.symm (C.chart.right_inv hy).symm)
  obtain ⟨hp, hb, hb'⟩ := axisBase d a p w W hW hbase (hid.trans (hforward w hw))
  have hπ : ASDGeometry.normalProjection w = 0 := axisNormal d C p hy
  have hsub : C.chart.target ⊆ T.target := by
    intro y h
    rw [htarget] at h
    exact h.1
  refine ⟨hp, hb', hπ, ?_, ?_⟩
  · exact (congrArg F (hzero p).symm).trans (hright _ (hsub hy))
  · filter_upwards [translatedSource C.chart.source C.chart.open_source w hw] with v hv
    have he := chartValue d F T a C hright hsub hforward _ hv
    exact he.trans (congrArg F (translateFibre d a p w v hb hπ))

-- Combine the pointwise normal computation with the coordinate
-- identities before quantifying over the positive tangent frame.
set_option maxHeartbeats 900000 in
private theorem positiveAtSurface :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (s : ℝ) (W : Set (Model 2)) (a : Completion.Surface d) (C : ASDGeometry.AdaptedNormalChart G),
    (∀ p, T.symm (Completion.surfaceMap d p) = (⟨p, 0⟩ : NormalTotal d)) →
    (∀ y ∈ T.target, F (T.symm y) = y) →
    (∀ (p a : Completion.Surface d) (hp : p ∈ localBaseSet d a),
      let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d a p hp).symm v⟩
      fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 =
        ContinuousLinearMap.id ℝ (Model 2)) →
    W ⊆ (surfaceChart d a).source →
    C.chart.source = {w | ASDGeometry.baseCoordinates w ∈ W ∧ ASDGeometry.normalRadius w < s} →
    C.chart.target = {y | y ∈ T.target ∧ (T.symm y).proj ∈ localBaseSet d a ∧
      (surfaceChart d a).symm (T.symm y).proj ∈ W ∧ q (T.symm y) < s ^ 2} →
    (∀ w ∈ C.chart.source,
      let p := surfaceChart d a (ASDGeometry.baseCoordinates w)
      T.symm (C.chart w) = ⟨p, normalVector d a p (ASDGeometry.normalProjection w)⟩) →
    ∀ p : Completion.Surface d, Completion.surfaceMap d p ∈ C.chart.target →
      let w := C.chart.symm (Completion.surfaceMap d p)
      (p ∈ localBaseSet d a ∧ ASDGeometry.baseCoordinates w = (surfaceChart d a).symm p ∧
        ASDGeometry.normalProjection w = 0 ∧
        (∀ i : Fin 2, (completedTangentImage d p).mkQ
        (ASDNormalConventions.chartNormalFrame G C p i) = orientedNormalFrame d a i p)) ∧
      ∀ t : Fin 2 → TangentSpace (𝓡 2) p, 0 < G.surfaceOrientation.topForm p t →
        0 < G.ambientOrientation.topForm (Completion.surfaceMap d p)
          ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (t 0),
            mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (t 1),
            ASDNormalConventions.chartNormalFrame G C p 0,
            ASDNormalConventions.chartNormalFrame G C p 1] := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro F T s W a C hzero hright hvertical hW hsource htarget hforward p hy
  obtain ⟨hp, hb, hπ, hF, hline⟩ :=
    centreAndGerm d F T s W a C hzero hright hW hsource htarget hforward p hy
  obtain ⟨hf, hpos⟩ :=
    vertical_normalization_determines_the_chart_normal_frame d F a C p hp
      (C.chart.map_target hy) hF (hvertical p a hp) hline
  exact ⟨⟨hp, hb, hπ, hf⟩, hpos⟩

set_option maxHeartbeats 900000 in
theorem adapted_tube_charts_have_the_positive_normal_orientation :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (s : ℝ) (W : Set (Model 2)) (a : Completion.Surface d) (C : ASDGeometry.AdaptedNormalChart G),
    (∀ p, T.symm (Completion.surfaceMap d p) = (⟨p, 0⟩ : NormalTotal d)) →
    (∀ y ∈ T.target, F (T.symm y) = y) →
    (∀ (p a : Completion.Surface d) (hp : p ∈ localBaseSet d a),
      let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d a p hp).symm v⟩
      fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 =
        ContinuousLinearMap.id ℝ (Model 2)) →
    W ⊆ (surfaceChart d a).source →
    C.chart.source = {w | ASDGeometry.baseCoordinates w ∈ W ∧ ASDGeometry.normalRadius w < s} →
    C.chart.target = {y | y ∈ T.target ∧ (T.symm y).proj ∈ localBaseSet d a ∧
      (surfaceChart d a).symm (T.symm y).proj ∈ W ∧ q (T.symm y) < s ^ 2} →
    (∀ w ∈ C.chart.source,
      let p := surfaceChart d a (ASDGeometry.baseCoordinates w)
      T.symm (C.chart w) = ⟨p, normalVector d a p (ASDGeometry.normalProjection w)⟩) →
    ASDNormalConventions.PositiveNormalChartCondition G C ∧
    ∀ p : Completion.Surface d, Completion.surfaceMap d p ∈ C.chart.target →
      let w := C.chart.symm (Completion.surfaceMap d p)
      p ∈ localBaseSet d a ∧ ASDGeometry.baseCoordinates w = (surfaceChart d a).symm p ∧
      ASDGeometry.normalProjection w = 0 ∧
      (∀ i : Fin 2, (completedTangentImage d p).mkQ
        (ASDNormalConventions.chartNormalFrame G C p i) = orientedNormalFrame d a i p) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro F T s W a C hzero hright hvertical hW hsource htarget hforward
  have h := positiveAtSurface d F T s W a C hzero hright hvertical hW hsource htarget hforward
  constructor
  · intro p hy
    exact (h p hy).2
  · intro p hy
    exact (h p hy).1

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (s : ℝ) (W : Set (Model 2)) (a : Completion.Surface d) (C : ASDGeometry.AdaptedNormalChart G),
    (∀ p, T.symm (Completion.surfaceMap d p) = (⟨p, 0⟩ : NormalTotal d)) →
    (∀ y ∈ T.target, F (T.symm y) = y) →
    (∀ (p a : Completion.Surface d) (hp : p ∈ localBaseSet d a),
      let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d a p hp).symm v⟩
      fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 =
        ContinuousLinearMap.id ℝ (Model 2)) →
    W ⊆ (surfaceChart d a).source →
    C.chart.source = {w | ASDGeometry.baseCoordinates w ∈ W ∧ ASDGeometry.normalRadius w < s} →
    C.chart.target = {y | y ∈ T.target ∧ (T.symm y).proj ∈ localBaseSet d a ∧
      (surfaceChart d a).symm (T.symm y).proj ∈ W ∧ q (T.symm y) < s ^ 2} →
    (∀ w ∈ C.chart.source,
      let p := surfaceChart d a (ASDGeometry.baseCoordinates w)
      T.symm (C.chart w) = ⟨p, normalVector d a p (ASDGeometry.normalProjection w)⟩) →
    ASDNormalConventions.PositiveNormalChartCondition G C ∧
    ∀ p : Completion.Surface d, Completion.surfaceMap d p ∈ C.chart.target →
      let w := C.chart.symm (Completion.surfaceMap d p)
      p ∈ localBaseSet d a ∧ ASDGeometry.baseCoordinates w = (surfaceChart d a).symm p ∧
      ASDGeometry.normalProjection w = 0 ∧
      (∀ i : Fin 2, (completedTangentImage d p).mkQ
        (ASDNormalConventions.chartNormalFrame G C p i) = orientedNormalFrame d a i p) := adapted_tube_charts_have_the_positive_normal_orientation

end KnotHolonomy.ProofExecution20261113.OriginalAdaptedTubeChartsHaveThePositiveNormalOrientation
