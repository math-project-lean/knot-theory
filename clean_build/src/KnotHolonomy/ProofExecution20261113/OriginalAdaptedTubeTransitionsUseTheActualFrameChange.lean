import KnotHolonomy.ProofExecution20261113.OriginalClosedSubtubesCarryAllPrescribedAdaptedCharts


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
open OriginalASDLinearizationToNativeFredholm
open OriginalRelativeNormalMetricGivesASmoothSquaredRadius
open OriginalRelativeTubeCarriesAdaptedNormalChartsOfOneRadius
open OriginalUniformRelativeTubeHasClosedSmallerImages
open OriginalAdaptedChartsRestrictToPrescribedBaseWindows
open OriginalClosedSubtubesCarryAllPrescribedAdaptedCharts
open ASDGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalAdaptedTubeTransitionsUseTheActualFrameChange

-- A coordinate overlap is open near x, even if the original tube
-- was chosen with a closed smaller disk inside its source.
private theorem overlapNear
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (B C : AdaptedNormalChart G) (x : Model 4)
    (hx : x ∈ C.chart.source) (ht : C.chart x ∈ B.chart.target) :
    ∀ᶠ y in 𝓝 x, y ∈ C.chart.source ∧ C.chart y ∈ B.chart.target := by
  have hc := C.chart.continuousAt hx
  exact (C.chart.open_source.eventually_mem hx).and
    (hc.eventually (B.chart.open_target.eventually_mem ht))

-- Work with the ambient derivative before taking the inverse of the
-- derivative of the complement inclusion. This calculation includes
-- the axis and therefore has no nonvanishing hypothesis.
set_option maxHeartbeats 900000 in
private theorem overlapDerivative :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
  letI := G.ambientCharts; letI := G.ambientManifold
  ∀ (B C : AdaptedNormalChart G) (x : Model 4),
    x ∈ C.chart.source → C.chart x ∈ B.chart.target →
    let f := B.chart.symm ∘ C.chart
    ContDiffAt ℝ ∞ f x ∧
      (∀ u : Model 4,
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) B.chart (f x)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).symm (fderiv ℝ f x u)) : Model 4) =
        mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)) := by
  intro K d G
  let := G.ambientCharts; let := G.ambientManifold
  dsimp only
  intro B C x hx ht
  let f := B.chart.symm ∘ C.chart
  have hC := C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hx)
  have hi := B.smooth_inverse.contMDiffAt (B.chart.open_target.mem_nhds ht)
  have hf : ContMDiffAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) ∞ f x :=
    hi.comp x hC
  have hy : f x ∈ B.chart.source := B.chart.map_target ht
  have hB := B.smooth.contMDiffAt (B.chart.open_source.mem_nhds hy)
  have he : C.chart =ᶠ[𝓝 x] B.chart ∘ f := by
    filter_upwards [overlapNear B C x hx ht] with y h
    exact (B.chart.right_inv h.2).symm
  refine ⟨hf.contDiffAt, ?_⟩
  intro u
  have hd := he.mfderiv_eq (I := 𝓘(ℝ, Model 4)) (I' := 𝓡 4)
  have hBm := hB.mdifferentiableAt (by simp)
  have hfm := hf.mdifferentiableAt (by simp)
  rw [hd, mfderiv_comp x hBm hfm, mfderiv_eq_fderiv]
  rfl

-- Both tangent fibers are represented by Model 4. First identify the
-- complement points and then evaluate the very same inverse inclusion.
set_option maxHeartbeats 900000 in
private theorem overlapComplement :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
  letI := G.ambientCharts; letI := G.ambientManifold
  ∀ (B C : AdaptedNormalChart G) (x : Model 4),
    ∀ hx : x ∈ C.chart.source,
    C.chart x ∈ B.chart.target →
    let f := B.chart.symm ∘ C.chart;
      (∀ u : Model 4,
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) B.chart (f x)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).symm (fderiv ℝ f x u)) : Model 4) =
        mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)) →
      ∀ hn : ¬ (x 2 = 0 ∧ x 3 = 0),
        ∃ (hy : f x ∈ B.chart.source) (hm : ¬ (f x 2 = 0 ∧ f x 3 = 0)),
          normalChartPoint G B (f x) hy hm = normalChartPoint G C x hx hn ∧
          ∀ u : Model 4,
            (normalChartVector G B (f x) hy hm (fderiv ℝ f x u) : Model 4) =
            normalChartVector G C x hx hn u := by
  intro K d G
  let := G.ambientCharts; let := G.ambientManifold
  dsimp only
  intro B C x hx ht hd hn
  let f := B.chart.symm ∘ C.chart
  have hy : f x ∈ B.chart.source := B.chart.map_target ht
  have he : B.chart (f x) = C.chart x := B.chart.right_inv ht
  have hm : ¬ (f x 2 = 0 ∧ f x 3 = 0) := by
    intro hz
    have hr := (B.surface_iff (f x) hy).mpr hz
    rw [he] at hr
    exact hn ((C.surface_iff x hx).mp hr)
  have hp : normalChartPoint G B (f x) hy hm = normalChartPoint G C x hx hn :=
    Subtype.ext he
  refine ⟨hy, hm, hp, ?_⟩
  intro u
  let lift : ASDGeometry.Complement G → Model 4 → Model 4 :=
    fun q w => inclusionDerivativeInverse G q w
  exact congrArg₂ lift hp (hd u)

-- The normal vector is read in C and then expressed in B. Rewriting
-- the total-space element at once keeps its dependent fiber intact.
-- Eliminate the dependent pair before composing its two frame maps.
-- This way no comparison has to unfold either frame's linear operator.
set_option maxHeartbeats 1500000 in
private theorem readOtherFrame :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (a c p : Completion.Surface d) (u w : Model 2) (z : NormalTotal d),
    z = ⟨p, normalVector d c p u⟩ →
    w = normalCoordinates d a z.proj z.snd →
    w = normalCoordinates d a p (normalVector d c p u) := by
  intro K d
  dsimp only
  intro a c p u w z hz hw
  subst z
  exact hw

set_option maxHeartbeats 4500000 in
private theorem overlapCoordinates :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
      (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
      (D : Completion.Surface d → AdaptedNormalChart G),
    (∀ a, IsOpen (W a) ∧ (surfaceChart d a).symm a ∈ W a ∧
      W a ⊆ (surfaceChart d a).source) →
    (∀ a : Completion.Surface d,
      (D a).chart.source = {w | ASDGeometry.baseCoordinates w ∈ W a ∧
        ASDGeometry.normalRadius w < s} ∧
      (D a).chart.target = {y | y ∈ T.target ∧ (T.symm y).proj ∈ localBaseSet d a ∧
        (surfaceChart d a).symm (T.symm y).proj ∈ W a ∧ q (T.symm y) < s ^ 2} ∧
      Completion.surfaceMap d a ∈ (D a).chart.target ∧
      (∀ w ∈ (D a).chart.source,
        let p := surfaceChart d a (ASDGeometry.baseCoordinates w)
        T.symm ((D a).chart w) = ⟨p, normalVector d a p (ASDGeometry.normalProjection w)⟩ ∧
        q (T.symm ((D a).chart w)) = ASDGeometry.normalRadius w ^ 2 ∧
        (T.symm ((D a).chart w)).proj = p ∧
        ((D a).chart w = Completion.surfaceMap d p ↔ w 2 = 0 ∧ w 3 = 0)) ∧
      (∀ y ∈ (D a).chart.target,
        let x := T.symm y
        ASDGeometry.baseCoordinates ((D a).chart.symm y) = (surfaceChart d a).symm x.proj ∧
        ASDGeometry.normalProjection ((D a).chart.symm y) = normalCoordinates d a x.proj x.snd ∧
        ASDGeometry.normalRadius ((D a).chart.symm y) ^ 2 = q x ∧
        (ASDGeometry.normalProjection ((D a).chart.symm y) = 0 ↔ x.snd = 0))) →
    ∀ (a c : Completion.Surface d) (x : Model 4),
      x ∈ (D c).chart.source →
      (D c).chart x ∈ (D a).chart.target →
      let f := (D a).chart.symm ∘ (D c).chart
      let p := surfaceChart d c ∘ baseCoordinates
      baseCoordinates (f x) ∈ W a ∧ baseCoordinates x ∈ W c ∧
      p =ᶠ[𝓝 x] surfaceChart d a ∘ baseCoordinates ∘ f ∧
      (∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
        normalCoordinates d a (p y) (normalVector d c (p y) (ASDGeometry.normalProjection y))) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro T W s D _hW hD a c x hx ht
  let f := (D a).chart.symm ∘ (D c).chart
  let p := surfaceChart d c ∘ baseCoordinates
  have hbase (i : Completion.Surface d) (w : Model 4)
      (hw : w ∈ (D i).chart.source) : baseCoordinates w ∈ W i := by
    rw [(hD i).1] at hw
    exact hw.1
  have hcoord (y : Model 4) (hy : y ∈ (D c).chart.source)
      (hty : (D c).chart y ∈ (D a).chart.target) :
      p y = surfaceChart d a (baseCoordinates (f y)) ∧
      ASDGeometry.normalProjection (f y) =
        normalCoordinates d a (p y) (normalVector d c (p y) (ASDGeometry.normalProjection y)) := by
    have hfor := (hD c).2.2.2.1 y hy
    have hinv := (hD a).2.2.2.2 ((D c).chart y) hty
    have htotal : T.symm ((D c).chart y) =
        (⟨p y, normalVector d c (p y) (ASDGeometry.normalProjection y)⟩ : NormalTotal d) :=
      hfor.1
    have hproj : (T.symm ((D c).chart y)).proj = p y := hfor.2.2.1
    have hm : f y ∈ (D a).chart.source := (D a).chart.map_target hty
    have he : (D a).chart (f y) = (D c).chart y := (D a).chart.right_inv hty
    have hp : (T.symm ((D a).chart (f y))).proj = surfaceChart d a (baseCoordinates (f y)) :=
      ((hD a).2.2.2.1 (f y) hm).2.2.1
    let readBase : Completion.Ambient d → Completion.Surface d := fun t => (T.symm t).proj
    refine ⟨hproj.symm.trans ((congrArg readBase he.symm).trans hp), ?_⟩
    exact readOtherFrame d a c (p y) (ASDGeometry.normalProjection y)
      (ASDGeometry.normalProjection (f y)) (T.symm ((D c).chart y)) htotal hinv.2.1
  have he := overlapNear (D a) (D c) x hx ht
  have hb := hbase a (f x) ((D a).chart.map_target ht)
  have hc := hbase c x hx
  refine ⟨hb, hc, ?_, ?_⟩
  · filter_upwards [he] with y hy
    exact (hcoord y hy.1 hy.2).1
  · filter_upwards [he] with y hy
    exact (hcoord y hy.1 hy.2).2

set_option maxHeartbeats 900000 in
theorem adapted_tube_transitions_use_the_actual_frame_change :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
      (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
      (D : Completion.Surface d → AdaptedNormalChart G),
    (∀ a, IsOpen (W a) ∧ (surfaceChart d a).symm a ∈ W a ∧
      W a ⊆ (surfaceChart d a).source) →
    (∀ a : Completion.Surface d,
      (D a).chart.source = {w | ASDGeometry.baseCoordinates w ∈ W a ∧
        ASDGeometry.normalRadius w < s} ∧
      (D a).chart.target = {y | y ∈ T.target ∧ (T.symm y).proj ∈ localBaseSet d a ∧
        (surfaceChart d a).symm (T.symm y).proj ∈ W a ∧ q (T.symm y) < s ^ 2} ∧
      Completion.surfaceMap d a ∈ (D a).chart.target ∧
      (∀ w ∈ (D a).chart.source,
        let p := surfaceChart d a (ASDGeometry.baseCoordinates w)
        T.symm ((D a).chart w) = ⟨p, normalVector d a p (ASDGeometry.normalProjection w)⟩ ∧
        q (T.symm ((D a).chart w)) = ASDGeometry.normalRadius w ^ 2 ∧
        (T.symm ((D a).chart w)).proj = p ∧
        ((D a).chart w = Completion.surfaceMap d p ↔ w 2 = 0 ∧ w 3 = 0)) ∧
      (∀ y ∈ (D a).chart.target,
        let x := T.symm y
        ASDGeometry.baseCoordinates ((D a).chart.symm y) = (surfaceChart d a).symm x.proj ∧
        ASDGeometry.normalProjection ((D a).chart.symm y) = normalCoordinates d a x.proj x.snd ∧
        ASDGeometry.normalRadius ((D a).chart.symm y) ^ 2 = q x ∧
        (ASDGeometry.normalProjection ((D a).chart.symm y) = 0 ↔ x.snd = 0))) →
    ∀ (a c : Completion.Surface d) (x : Model 4),
      ∀ hx : x ∈ (D c).chart.source,
      (D c).chart x ∈ (D a).chart.target →
      let f := (D a).chart.symm ∘ (D c).chart
      let p := surfaceChart d c ∘ baseCoordinates
      (f x ∈ (D a).chart.source) ∧
      (D a).chart (f x) = (D c).chart x ∧
      ContDiffAt ℝ ∞ f x ∧
      baseCoordinates (f x) ∈ W a ∧ baseCoordinates x ∈ W c ∧
      p =ᶠ[𝓝 x] surfaceChart d a ∘ baseCoordinates ∘ f ∧
      (∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
        normalCoordinates d a (p y) (normalVector d c (p y) (ASDGeometry.normalProjection y))) ∧
      (∀ u : Model 4,
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (D a).chart (f x)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).symm (fderiv ℝ f x u)) : Model 4) =
        mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (D c).chart x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)) ∧
      ∀ hn : ¬ (x 2 = 0 ∧ x 3 = 0),
        ∃ (hy : f x ∈ (D a).chart.source) (hm : ¬ (f x 2 = 0 ∧ f x 3 = 0)),
          normalChartPoint G (D a) (f x) hy hm = normalChartPoint G (D c) x hx hn ∧
          ∀ u : Model 4,
            (normalChartVector G (D a) (f x) hy hm (fderiv ℝ f x u) : Model 4) =
            normalChartVector G (D c) x hx hn u := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro T W s D hW hD a c x hx ht
  obtain ⟨hf, hd⟩ := overlapDerivative G (D a) (D c) x hx ht
  obtain ⟨ha, hc, hp, hn⟩ := overlapCoordinates d T W s D hW hD a c x hx ht
  exact ⟨(D a).chart.map_target ht, (D a).chart.right_inv ht,
    hf, ha, hc, hp, hn, hd, overlapComplement G (D a) (D c) x hx ht hd⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
      (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
      (D : Completion.Surface d → AdaptedNormalChart G),
    (∀ a, IsOpen (W a) ∧ (surfaceChart d a).symm a ∈ W a ∧
      W a ⊆ (surfaceChart d a).source) →
    (∀ a : Completion.Surface d,
      (D a).chart.source = {w | ASDGeometry.baseCoordinates w ∈ W a ∧
        ASDGeometry.normalRadius w < s} ∧
      (D a).chart.target = {y | y ∈ T.target ∧ (T.symm y).proj ∈ localBaseSet d a ∧
        (surfaceChart d a).symm (T.symm y).proj ∈ W a ∧ q (T.symm y) < s ^ 2} ∧
      Completion.surfaceMap d a ∈ (D a).chart.target ∧
      (∀ w ∈ (D a).chart.source,
        let p := surfaceChart d a (ASDGeometry.baseCoordinates w)
        T.symm ((D a).chart w) = ⟨p, normalVector d a p (ASDGeometry.normalProjection w)⟩ ∧
        q (T.symm ((D a).chart w)) = ASDGeometry.normalRadius w ^ 2 ∧
        (T.symm ((D a).chart w)).proj = p ∧
        ((D a).chart w = Completion.surfaceMap d p ↔ w 2 = 0 ∧ w 3 = 0)) ∧
      (∀ y ∈ (D a).chart.target,
        let x := T.symm y
        ASDGeometry.baseCoordinates ((D a).chart.symm y) = (surfaceChart d a).symm x.proj ∧
        ASDGeometry.normalProjection ((D a).chart.symm y) = normalCoordinates d a x.proj x.snd ∧
        ASDGeometry.normalRadius ((D a).chart.symm y) ^ 2 = q x ∧
        (ASDGeometry.normalProjection ((D a).chart.symm y) = 0 ↔ x.snd = 0))) →
    ∀ (a c : Completion.Surface d) (x : Model 4),
      ∀ hx : x ∈ (D c).chart.source,
      (D c).chart x ∈ (D a).chart.target →
      let f := (D a).chart.symm ∘ (D c).chart
      let p := surfaceChart d c ∘ baseCoordinates
      (f x ∈ (D a).chart.source) ∧
      (D a).chart (f x) = (D c).chart x ∧
      ContDiffAt ℝ ∞ f x ∧
      baseCoordinates (f x) ∈ W a ∧ baseCoordinates x ∈ W c ∧
      p =ᶠ[𝓝 x] surfaceChart d a ∘ baseCoordinates ∘ f ∧
      (∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
        normalCoordinates d a (p y) (normalVector d c (p y) (ASDGeometry.normalProjection y))) ∧
      (∀ u : Model 4,
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (D a).chart (f x)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).symm (fderiv ℝ f x u)) : Model 4) =
        mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (D c).chart x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)) ∧
      ∀ hn : ¬ (x 2 = 0 ∧ x 3 = 0),
        ∃ (hy : f x ∈ (D a).chart.source) (hm : ¬ (f x 2 = 0 ∧ f x 3 = 0)),
          normalChartPoint G (D a) (f x) hy hm = normalChartPoint G (D c) x hx hn ∧
          ∀ u : Model 4,
            (normalChartVector G (D a) (f x) hy hm (fderiv ℝ f x u) : Model 4) =
            normalChartVector G (D c) x hx hn u := adapted_tube_transitions_use_the_actual_frame_change

end KnotHolonomy.ProofExecution20261113.OriginalAdaptedTubeTransitionsUseTheActualFrameChange
