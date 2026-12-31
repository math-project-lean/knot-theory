import KnotHolonomy.ProofExecution20261113.CompletionOrientedNormalFrame
import KnotHolonomy.SourceRevision20261111.SourceNormalConventionContractDefinitions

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
open ASDGeometry ASDNormalConventions

open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionOrientedNormalFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalChartOverlapDeterminesNormalBlocks

-- Use continuous linear maps for the two coordinate operations defined
-- by explicit sums in the contract. This also supplies their derivatives.
set_option maxHeartbeats 900000 in
private def axisLinear : Model 2 →L[ℝ] Model 4 :=
  (innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)).smulRight
      (EuclideanSpace.basisFun (Fin 4) ℝ 0) +
    (innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 1)).smulRight
      (EuclideanSpace.basisFun (Fin 4) ℝ 1)

set_option maxHeartbeats 900000 in
private def baseLinear : Model 4 →L[ℝ] Model 2 :=
  (innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ 0)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
    (innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ 1)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)

set_option maxHeartbeats 900000 in
private theorem axisValue :
    (axisLinear : Model 2 → Model 4) = axisCoordinates := by
  funext x
  simp [axisLinear, axisCoordinates, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]

set_option maxHeartbeats 900000 in
private theorem baseValue :
    (baseLinear : Model 4 → Model 2) = baseCoordinates := by
  funext z
  simp [baseLinear, baseCoordinates, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]

set_option maxHeartbeats 900000 in
private theorem axisDerivative (x : Model 2) :
    HasFDerivAt axisCoordinates axisLinear x := by
  rw [← axisValue]
  exact axisLinear.hasFDerivAt

set_option maxHeartbeats 900000 in
private theorem baseDerivative (z : Model 4) :
    HasFDerivAt baseCoordinates baseLinear z := by
  rw [← baseValue]
  exact baseLinear.hasFDerivAt

-- Evaluate the contract's coordinates on the translated normal plane.
-- The identity on the first two components is what allows the frame
-- change to be held fixed on this entire plane.
set_option maxHeartbeats 900000 in
private theorem baseOnAxis (x : Model 2) :
    baseCoordinates (axisCoordinates x) = x := by
  ext i
  fin_cases i <;> simp [axisCoordinates, baseCoordinates,
    EuclideanSpace.basisFun_apply]

set_option maxHeartbeats 900000 in
private theorem baseOnNormal (w : Model 2) :
    baseCoordinates (normalInclusion w) = 0 := by
  simp [baseCoordinates, normalInclusion, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]

set_option maxHeartbeats 900000 in
private theorem normalOnAxis (x : Model 2) :
    normalProjection (axisCoordinates x) = 0 := by
  simp [normalProjection, axisCoordinates, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]

set_option maxHeartbeats 900000 in
private theorem normalOnNormal (w : Model 2) :
    normalProjection (normalInclusion w) = w := by
  ext i
  fin_cases i <;> simp [normalProjection, normalInclusion,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

set_option maxHeartbeats 900000 in
private def fiber (x w : Model 2) : Model 4 :=
  axisCoordinates x + normalInclusion w

set_option maxHeartbeats 900000 in
private theorem fiberCoordinates (x w : Model 2) :
    baseCoordinates (fiber x w) = x ∧ normalProjection (fiber x w) = w := by
  constructor
  · have hadd (z z' : Model 4) :
        baseCoordinates (z + z') = baseCoordinates z + baseCoordinates z' := by
      rw [← baseValue]
      exact map_add baseLinear z z'
    rw [fiber, hadd, baseOnAxis, baseOnNormal, add_zero]
  · rw [fiber, map_add, normalOnAxis, normalOnNormal, zero_add]

set_option maxHeartbeats 900000 in
private theorem fiberZero (x : Model 2) :
    fiber x 0 = axisCoordinates x := by
  rw [fiber, map_zero, add_zero]

set_option maxHeartbeats 900000 in
private theorem fiberDerivative (x : Model 2) :
    HasFDerivAt (fiber x) normalInclusion 0 := by
  exact normalInclusion.hasFDerivAt.const_add (axisCoordinates x)

-- Pull back the ambient germ along the affine inclusion. Although R
-- depends on the base coordinate, the resulting germ is a single CLM.
set_option maxHeartbeats 900000 in
private theorem fixedBaseGerm
    (f : Model 4 → Model 4)
    (R : Model 2 → Model 2 →L[ℝ] Model 2) (x : Model 2)
    (hn : ∀ᶠ z in 𝓝 (axisCoordinates x),
      normalProjection (f z) = R (baseCoordinates z) (normalProjection z)) :
    normalProjection ∘ f ∘ fiber x =ᶠ[𝓝 (0 : Model 2)] ⇑(R x) := by
  have ht : Tendsto (fiber x) (𝓝 0) (𝓝 (axisCoordinates x)) := by
    rw [← fiberZero x]
    exact (fiberDerivative x).continuousAt
  filter_upwards [ht.eventually hn] with w hw
  change normalProjection (f (fiber x w)) = R x w
  rw [hw, (fiberCoordinates x w).1, (fiberCoordinates x w).2]

-- In the chain rule keep the actual ambient derivative as a factor.
-- This yields the exact block appearing in normalTransition.
set_option maxHeartbeats 900000 in
private theorem fiberChainRule
    (f : Model 4 → Model 4) (x : Model 2)
    (hf : DifferentiableAt ℝ f (axisCoordinates x)) :
    HasFDerivAt (normalProjection ∘ f ∘ fiber x)
      (normalProjection.comp
        ((fderiv ℝ f (axisCoordinates x)).comp normalInclusion)) 0 := by
  have hd : HasFDerivAt f (fderiv ℝ f (axisCoordinates x)) (fiber x 0) := by
    rw [fiberZero]
    exact hf.hasFDerivAt
  have hdf : HasFDerivAt (f ∘ fiber x)
      ((fderiv ℝ f (axisCoordinates x)).comp normalInclusion) 0 :=
    hd.comp 0 (fiberDerivative x)
  exact normalProjection.hasFDerivAt.comp 0 hdf

set_option maxHeartbeats 900000 in
private theorem normalBlockAt
    (f : Model 4 → Model 4)
    (R : Model 2 → Model 2 →L[ℝ] Model 2) (x : Model 2)
    (hf : DifferentiableAt ℝ f (axisCoordinates x))
    (hn : ∀ᶠ z in 𝓝 (axisCoordinates x),
      normalProjection (f z) = R (baseCoordinates z) (normalProjection z)) :
    normalProjection.comp
      ((fderiv ℝ f (axisCoordinates x)).comp normalInclusion) = R x := by
  have hr : HasFDerivAt (normalProjection ∘ f ∘ fiber x) (R x) 0 :=
    (R x).hasFDerivAt.congr_of_eventuallyEq (fixedBaseGerm f R x hn)
  exact (fiberChainRule f x hf).unique hr

-- On the base the same chain rule uses the other pair of coordinate
-- maps. The intermediate point is f (axisCoordinates x), even when f
-- was specified only on an overlap.
set_option maxHeartbeats 900000 in
private theorem axisChainRule (f : Model 4 → Model 4) (x : Model 2)
    (hf : DifferentiableAt ℝ f (axisCoordinates x)) :
    HasFDerivAt (baseCoordinates ∘ f ∘ axisCoordinates)
      (baseLinear.comp ((fderiv ℝ f (axisCoordinates x)).comp axisLinear)) x := by
  have h₁ : HasFDerivAt (f ∘ axisCoordinates)
      ((fderiv ℝ f (axisCoordinates x)).comp axisLinear) x :=
    hf.hasFDerivAt.comp x (axisDerivative x)
  have h₂ := baseDerivative ((f ∘ axisCoordinates) x)
  exact h₂.comp x h₁

-- The pointwise normal identity at a nearby axis point alone would
-- give no derivative there. Pull back a neighborhood of neighborhoods
-- to retain the entire identity around every such point.
set_option maxHeartbeats 900000 in
private theorem normalBlocksNear
    (f : Model 4 → Model 4)
    (R : Model 2 → Model 2 →L[ℝ] Model 2) (x : Model 2)
    (hf : ∀ᶠ z in 𝓝 (axisCoordinates x), DifferentiableAt ℝ f z)
    (hn : ∀ᶠ z in 𝓝 (axisCoordinates x),
      normalProjection (f z) = R (baseCoordinates z) (normalProjection z)) :
    ∀ᶠ y in 𝓝 x, normalProjection.comp
      ((fderiv ℝ f (axisCoordinates y)).comp normalInclusion) = R y := by
  have ht : Tendsto axisCoordinates (𝓝 x) (𝓝 (axisCoordinates x)) :=
    (axisDerivative x).continuousAt
  filter_upwards [ht.eventually hf, ht.eventually hn.eventually_nhds] with y hy he
  exact normalBlockAt f R y hy he

-- Restrict the chart identity to the axis with both domains retained.
-- Neither chart needs global continuity for this step.
set_option maxHeartbeats 900000 in
private theorem baseOverlapNear {K : Representative} {d : ImmersedDisk K}
    (S T : Model 2 → Completion.Surface d) (U V : Set (Model 2))
    (f : Model 4 → Model 4) (x : Model 2)
    (h : ∀ᶠ z in 𝓝 (axisCoordinates x),
      baseCoordinates z ∈ U ∧ baseCoordinates (f z) ∈ V ∧
      S (baseCoordinates z) = T (baseCoordinates (f z))) :
    let b := baseCoordinates ∘ f ∘ axisCoordinates
    ∀ᶠ y in 𝓝 x, y ∈ U ∧ b y ∈ V ∧ T (b y) = S y := by
  have ht : Tendsto axisCoordinates (𝓝 x) (𝓝 (axisCoordinates x)) :=
    (axisDerivative x).continuousAt
  dsimp only
  filter_upwards [ht.eventually h] with y hy
  rw [baseOnAxis] at hy
  exact ⟨hy.1, hy.2.1, hy.2.2.symm⟩

/- Recover the actual normal derivative block and the map induced on
the base from coordinate identities on an ambient neighborhood. -/
set_option maxHeartbeats 900000 in
private theorem axisNormalBlock :
∀ {K : Representative} {d : ImmersedDisk K} (S T : Model 2 → Completion.Surface d) (U V : Set (Model 2))
    (f : Model 4 → Model 4) (R : Model 2 → Model 2 →L[ℝ] Model 2)
    (x : Model 2),
  (∀ᶠ z in 𝓝 (axisCoordinates x),
    baseCoordinates z ∈ U ∧ baseCoordinates (f z) ∈ V ∧
    DifferentiableAt ℝ f z ∧
    S (baseCoordinates z) = T (baseCoordinates (f z)) ∧
    normalProjection (f z) = R (baseCoordinates z) (normalProjection z)) →
  let b := baseCoordinates ∘ f ∘ axisCoordinates
  let g := fun y => normalProjection.comp
    ((fderiv ℝ f (axisCoordinates y)).comp normalInclusion)
  x ∈ U ∧ b x ∈ V ∧ DifferentiableAt ℝ b x ∧ T ∘ b =ᶠ[𝓝 x] S ∧
  ∀ᶠ y in 𝓝 x, y ∈ U ∧ b y ∈ V ∧ g y = R y := by
  intro K d S T U V f R x hover
  let b := baseCoordinates ∘ f ∘ axisCoordinates
  let g := fun y => normalProjection.comp
    ((fderiv ℝ f (axisCoordinates y)).comp normalInclusion)
  have hb : ∀ᶠ y in 𝓝 x, y ∈ U ∧ b y ∈ V ∧ T (b y) = S y := by
    apply baseOverlapNear (d := d) S T U V f x
    filter_upwards [hover] with z hz
    exact ⟨hz.1, hz.2.1, hz.2.2.2.1⟩
  have hd : ∀ᶠ z in 𝓝 (axisCoordinates x), DifferentiableAt ℝ f z :=
    hover.mono fun _ hz => hz.2.2.1
  have hg : ∀ᶠ y in 𝓝 x, g y = R y := by
    apply normalBlocksNear f R x hd
    filter_upwards [hover] with z hz
    exact hz.2.2.2.2
  have hdb : DifferentiableAt ℝ b x :=
    (axisChainRule f x hd.self_of_nhds).differentiableAt
  have he : T ∘ b =ᶠ[𝓝 x] S := by
    filter_upwards [hb] with y hy
    exact hy.2.2
  have hx := hb.self_of_nhds
  refine ⟨hx.1, hx.2.1, hdb, he, ?_⟩
  filter_upwards [hb, hg] with y hy hgy
  exact ⟨hy.1, hy.2.1, hgy⟩

-- Chart C is the source of the coordinate change. On its source,
-- membership of C.chart z in the target of B.chart is an open condition.
set_option maxHeartbeats 900000 in
private theorem ambientOverlap
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (C B : AdaptedNormalChart G) (z : Model 4)
    (hz : z ∈ C.chart.source) (ht : C.chart z ∈ B.chart.target) :
    ∀ᶠ w in 𝓝 z,
      w ∈ C.chart.source ∧ C.chart w ∈ B.chart.target ∧
      B.chart.symm (C.chart w) ∈ B.chart.source := by
  have hc := C.chart.continuousAt hz
  have hs := C.chart.open_source.eventually_mem hz
  have hb := hc.eventually (B.chart.open_target.eventually_mem ht)
  filter_upwards [hs, hb] with w hw hbw
  exact ⟨hw, hbw, B.chart.map_target hbw⟩

-- Keep the dependence on the actual chart inverses here. This permits
-- use of the original normalTransition definition after restricting the
-- ambient chart change to the axis.
set_option maxHeartbeats 900000 in
private theorem chartBlocks
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (C B : AdaptedNormalChart G)
    (S T : Model 2 → Completion.Surface d) (U V : Set (Model 2))
    (R : Model 2 → Model 2 →L[ℝ] Model 2)
    (hU : ∀ z ∈ C.chart.source, baseCoordinates z ∈ U)
    (hV : ∀ z ∈ B.chart.source, baseCoordinates z ∈ V)
    (hchange : ∀ z ∈ C.chart.source, C.chart z ∈ B.chart.target →
      let f := B.chart.symm ∘ C.chart
      ContDiffAt ℝ ∞ f z ∧
      S ∘ baseCoordinates =ᶠ[𝓝 z] T ∘ baseCoordinates ∘ f ∧
      ∀ᶠ w in 𝓝 z, normalProjection (f w) =
        R (baseCoordinates w) (normalProjection w))
    (x : Model 2)
    (hx : axisCoordinates x ∈ C.chart.source)
    (ht : C.chart (axisCoordinates x) ∈ B.chart.target) :
    let g := normalTransition G C B
    let b := baseTransition G C B
    x ∈ U ∧ b x ∈ V ∧ DifferentiableAt ℝ b x ∧ T ∘ b =ᶠ[𝓝 x] S ∧
      ∀ᶠ y in 𝓝 x, y ∈ U ∧ b y ∈ V ∧ g y = R y := by
  let f := B.chart.symm ∘ C.chart
  have hopen := ambientOverlap C B (axisCoordinates x) hx ht
  have hh : ∀ᶠ z in 𝓝 (axisCoordinates x),
      baseCoordinates z ∈ U ∧ baseCoordinates (f z) ∈ V ∧
      DifferentiableAt ℝ f z ∧
      S (baseCoordinates z) = T (baseCoordinates (f z)) ∧
      normalProjection (f z) = R (baseCoordinates z) (normalProjection z) := by
    filter_upwards [hopen] with z hz
    have h := hchange z hz.1 hz.2.1
    have hd : DifferentiableAt ℝ f z :=
      h.1.differentiableAt (by simp)
    have he : S (baseCoordinates z) = T (baseCoordinates (f z)) :=
      h.2.1.eq_of_nhds
    have hn : normalProjection (f z) =
        R (baseCoordinates z) (normalProjection z) :=
      h.2.2.self_of_nhds
    exact ⟨hU z hz.1, hV (f z) hz.2.2, hd, he, hn⟩
  exact axisNormalBlock (d := d) S T U V f R x hh

-- The base chart agreement places the same physical point in both
-- domains of the oriented frame. Use the target chart only after
-- evaluating it at b y, and the source chart at y.
set_option maxHeartbeats 900000 in
private theorem frameOverlap :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (s t : Completion.Surface d) (y z : Model 2),
    y ∈ (surfaceChart d s).source →
    z ∈ (surfaceChart d t).source →
    surfaceChart d t z = surfaceChart d s y →
    surfaceChart d s y ∈ localBaseSet d t ∩ localBaseSet d s := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro s t y z hy hz he
  have hs : surfaceChart d s y ∈ (surfaceChart d s).target :=
    (surfaceChart d s).map_source hy
  have ht : surfaceChart d t z ∈ (surfaceChart d t).target :=
    (surfaceChart d t).map_source hz
  rw [(surfaceChart_spec d s).1] at hs
  rw [(surfaceChart_spec d t).1, he] at ht
  exact ⟨ht, hs⟩

set_option maxHeartbeats 900000 in
theorem chartOverlapBlocks :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (W : Completion.Surface d → Set (Model 2))
      (D : Completion.Surface d → ASDGeometry.AdaptedNormalChart G),
    (∀ a, IsOpen (W a) ∧ W a ⊆ (surfaceChart d a).source) →
    (∀ a, ∀ z ∈ (D a).chart.source, ASDGeometry.baseCoordinates z ∈ W a) →
    (∀ (a c : Completion.Surface d) (z : Model 4),
      z ∈ (D c).chart.source →
      (D c).chart z ∈ (D a).chart.target →
      let f := (D a).chart.symm ∘ (D c).chart
      let p := surfaceChart d c ∘ ASDGeometry.baseCoordinates
      ContDiffAt ℝ ∞ f z ∧
      p =ᶠ[𝓝 z] surfaceChart d a ∘ ASDGeometry.baseCoordinates ∘ f ∧
      ∀ᶠ y in 𝓝 z, ASDGeometry.normalProjection (f y) =
        normalCoordinates d a (p y) (normalVector d c (p y) (ASDGeometry.normalProjection y))) →
    ∀ (s t : Completion.Surface d) (x : Model 2),
      ASDNormalConventions.axisCoordinates x ∈ (D s).chart.source →
      (D s).chart (ASDNormalConventions.axisCoordinates x) ∈ (D t).chart.target →
      let g := ASDNormalConventions.normalTransition G (D s) (D t)
      let b := ASDNormalConventions.baseTransition G (D s) (D t)
      x ∈ W s ∧ b x ∈ W t ∧ DifferentiableAt ℝ b x ∧
      surfaceChart d t ∘ b =ᶠ[𝓝 x] surfaceChart d s ∧
      ∀ᶠ y in 𝓝 x,
        let p := surfaceChart d s y
        p ∈ localBaseSet d t ∩ localBaseSet d s ∧
        g y = (normalCoordinates d t p).comp (normalVector d s p) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro W D hW hsource hover s t x hx ht
  let S := surfaceChart d s
  let T := surfaceChart d t
  let g := normalTransition G (D s) (D t)
  let b := baseTransition G (D s) (D t)
  let R : Model 2 → Model 2 →L[ℝ] Model 2 := fun y =>
    (normalCoordinates d t (S y)).comp (normalVector d s (S y))
  -- Specialize the coordinate comparison at target t and source s.
  have hchange : ∀ z ∈ (D s).chart.source,
      (D s).chart z ∈ (D t).chart.target →
      let f := (D t).chart.symm ∘ (D s).chart
      ContDiffAt ℝ ∞ f z ∧
      S ∘ baseCoordinates =ᶠ[𝓝 z] T ∘ baseCoordinates ∘ f ∧
      ∀ᶠ w in 𝓝 z, normalProjection (f w) =
        R (baseCoordinates w) (normalProjection w) := by
    intro z hz hz'
    have h := hover t s z hz hz'
    refine ⟨h.1, h.2.1, ?_⟩
    filter_upwards [h.2.2] with w hw
    exact hw
  have hblocks : x ∈ W s ∧ b x ∈ W t ∧ DifferentiableAt ℝ b x ∧
      T ∘ b =ᶠ[𝓝 x] S ∧
      ∀ᶠ y in 𝓝 x, y ∈ W s ∧ b y ∈ W t ∧ g y = R y :=
    chartBlocks G (D s) (D t) S T (W s) (W t) R
      (hsource s) (hsource t) hchange x hx ht
  obtain ⟨hxs, hxt, hdb, he, hnear⟩ := hblocks
  refine ⟨hxs, hxt, hdb, he, ?_⟩
  filter_upwards [hnear, he] with y hy hey
  have hys : y ∈ (surfaceChart d s).source := (hW s).2 hy.1
  have hyt : b y ∈ (surfaceChart d t).source := (hW t).2 hy.2.1
  exact ⟨frameOverlap d s t y (b y) hys hyt hey, hy.2.2⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (W : Completion.Surface d → Set (Model 2))
      (D : Completion.Surface d → ASDGeometry.AdaptedNormalChart G),
    (∀ a, IsOpen (W a) ∧ W a ⊆ (surfaceChart d a).source) →
    (∀ a, ∀ z ∈ (D a).chart.source, ASDGeometry.baseCoordinates z ∈ W a) →
    (∀ (a c : Completion.Surface d) (z : Model 4),
      z ∈ (D c).chart.source →
      (D c).chart z ∈ (D a).chart.target →
      let f := (D a).chart.symm ∘ (D c).chart
      let p := surfaceChart d c ∘ ASDGeometry.baseCoordinates
      ContDiffAt ℝ ∞ f z ∧
      p =ᶠ[𝓝 z] surfaceChart d a ∘ ASDGeometry.baseCoordinates ∘ f ∧
      ∀ᶠ y in 𝓝 z, ASDGeometry.normalProjection (f y) =
        normalCoordinates d a (p y) (normalVector d c (p y) (ASDGeometry.normalProjection y))) →
    ∀ (s t : Completion.Surface d) (x : Model 2),
      ASDNormalConventions.axisCoordinates x ∈ (D s).chart.source →
      (D s).chart (ASDNormalConventions.axisCoordinates x) ∈ (D t).chart.target →
      let g := ASDNormalConventions.normalTransition G (D s) (D t)
      let b := ASDNormalConventions.baseTransition G (D s) (D t)
      x ∈ W s ∧ b x ∈ W t ∧ DifferentiableAt ℝ b x ∧
      surfaceChart d t ∘ b =ᶠ[𝓝 x] surfaceChart d s ∧
      ∀ᶠ y in 𝓝 x,
        let p := surfaceChart d s y
        p ∈ localBaseSet d t ∩ localBaseSet d s ∧
        g y = (normalCoordinates d t p).comp (normalVector d s p) := chartOverlapBlocks

end KnotHolonomy.ProofExecution20261113.OriginalChartOverlapDeterminesNormalBlocks
