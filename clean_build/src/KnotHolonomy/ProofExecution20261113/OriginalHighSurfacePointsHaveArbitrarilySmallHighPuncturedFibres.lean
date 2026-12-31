import KnotHolonomy.ProofExecution20261113.OriginalTheTubeProjectionFixesTheActualSurfaceAndReadsEachBase
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalHeightCutoffIsConstantOffTheTwoActualEnds

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Filter Function Bundle Manifold
open scoped _root_.Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionOrientedNormalFrame
open ASDNormalConventions (axisCoordinates)
open ASDGeometry

open OriginalTheTubeProjectionFixesTheActualSurfaceAndReadsEachBase
open OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Dots.Development.SphereIntegration

namespace KnotHolonomy.ProofExecution20261113.OriginalHighSurfacePointsHaveArbitrarilySmallHighPuncturedFibres

open private planeCoordinates from
  KnotHolonomy.ProofExecution20261113.OriginalTheTubeProjectionFixesTheActualSurfaceAndReadsEachBase
open private coordinateTests from
  KnotHolonomy.ProofExecution20261113.OriginalSplitNormalChangesRestrictToSmoothFourCoordinateChanges
open private height_end_iff from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalHeightCutoffIsConstantOffTheTwoActualEnds

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/-- Shrink in the normal plane, keeping the base point fixed. No smooth
height or differentiability at the singular surface is required. -/
private theorem highDisk
    (C : AdaptedNormalChart G) (x : Model 2)
    (V' : Set (Completion.Ambient d)) (ho : IsOpen V')
    (haxis : axisCoordinates x ∈ C.chart.source)
    (hv : C.chart (axisCoordinates x) ∈ V')
    (hh : 1 < actualCompletedHeight d (C.chart (axisCoordinates x)))
    (a : ℝ) (ha : 0 < a) :
    let f := fun v : Model 2 => axisCoordinates x + normalInclusion v
    let Y := C.chart ∘ f
    ∃ b : ℝ, 0 < b ∧ b < a ∧
      ∀ v : Model 2, ‖v‖ ≤ b →
        f v ∈ C.chart.source ∧ Y v ∈ V' ∧ 1 < actualCompletedHeight d (Y v) := by
  intro f Y
  have hzero : f 0 = axisCoordinates x := by simp [f]
  have hmem : f 0 ∈ C.chart.source := by
    rw [hzero]
    exact haxis
  have hf : Continuous f := continuous_const.add normalInclusion.continuous
  have hY : ContinuousAt Y 0 :=
    (C.chart.continuousAt hmem).comp hf.continuousAt
  have hYzero : Y 0 = C.chart (axisCoordinates x) := congrArg C.chart hzero
  have hV : Y 0 ∈ V' := by
    rw [hYzero]
    exact hv
  have hH : 1 < actualCompletedHeight d (Y 0) := by rw [hYzero]; exact hh
  have hcont : ContinuousAt (actualCompletedHeight d ∘ Y) 0 :=
    (actualCompletedHeight_continuous d).continuousAt.comp hY
  have hnear : ∀ᶠ v in 𝓝 (0 : Model 2),
      f v ∈ C.chart.source ∧ Y v ∈ V' ∧ 1 < actualCompletedHeight d (Y v) := by
    filter_upwards [hf.continuousAt.tendsto.eventually
      (C.chart.open_source.mem_nhds hmem), hY.tendsto.eventually (ho.mem_nhds hV),
      hcont.tendsto.eventually (lt_mem_nhds hH)] with v h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hset : {v : Model 2 | f v ∈ C.chart.source ∧ Y v ∈ V' ∧
      1 < actualCompletedHeight d (Y v)} ∈ 𝓝 (0 : Model 2) := hnear
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hset
  let b := min r a / 2
  have hb : 0 < b := half_pos (lt_min hr ha)
  have hsmall : b < min r a := half_lt_self (lt_min hr ha)
  refine ⟨b, hb, hsmall.trans_le (min_le_right _ _), ?_⟩
  intro v hv'
  apply hsub
  rw [Metric.mem_ball, dist_zero_right]
  exact hv'.trans_lt (hsmall.trans_le (min_le_left _ _))

/-- Realize each strictly positive radius in the smaller disk. -/
private theorem prescribedRadius (C : AdaptedNormalChart G) (x : Model 2)
    (V' : Set (Completion.Ambient d)) (b : ℝ)
    (hdisk : ∀ v : Model 2, ‖v‖ ≤ b →
      let z := axisCoordinates x + normalInclusion v
      z ∈ C.chart.source ∧ C.chart z ∈ V' ∧ 1 < actualCompletedHeight d (C.chart z))
    (r : ℝ) (hr : 0 < r) (hrb : r ≤ b) :
    ∃ z : Model 4, z ∈ C.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0) ∧
      baseCoordinates z = x ∧ normalRadius z = r ∧
      C.chart z ∈ V' ∧ 1 < actualCompletedHeight d (C.chart z) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let v : Model 2 := r • e
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
  have hv : ‖v‖ = r := by
    rw [show v = r • e from rfl, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  let z := axisCoordinates x + normalInclusion v
  obtain ⟨hz, hV, hh⟩ := hdisk v (hv.trans_le hrb)
  have hc := planeCoordinates x v
  have hrad : normalRadius z = r := hc.2.trans hv
  refine ⟨z, hz, ?_, hc.1, hrad, hV, hh⟩
  intro hzero
  have hp : normalProjection z = 0 := (coordinateTests z).1.mpr hzero
  have heq := (coordinateTests z).2.trans hrad
  rw [hp, norm_zero] at heq
  exact hr.ne heq

/-- The projection on a high cylinder may change the spatial point but
keeps its actual time. The open level is chosen strictly inside the tube. -/
private theorem projectedTime
    (P : Completion.Ambient d → Completion.Ambient d)
    (O : ℝ → Set (Completion.Ambient d)) (s : ℝ)
    (hend : ∀ a : ℝ, 0 < a → a < s / 2 →
      ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
      openEndMap (d := d) e p ∈ O a →
      ∃ u : UnitS3, P (openEndMap (d := d) e p) = openEndMap (d := d) e (u, p.2))
    (C : AdaptedNormalChart G) (z : Model 4)
    (hr : normalRadius z < s / 2)
    (htest : ∀ a : ℝ, 0 < a → (C.chart z ∈ O a ↔ normalRadius z < a))
    (hh : 1 < actualCompletedHeight d (C.chart z)) :
    actualCompletedHeight d (P (C.chart z)) = actualCompletedHeight d (C.chart z) ∧
    ∃ (e : Bool) (p : UnitS3 × Completion.PositiveTime) (u : UnitS3),
      1 < p.2.val ∧ C.chart z = openEndMap (d := d) e p ∧
      P (C.chart z) = openEndMap (d := d) e (u, p.2) := by
  obtain ⟨a, hra, ha⟩ := exists_between hr
  have hnonneg : 0 ≤ normalRadius z := (norm_nonneg _).trans_eq (coordinateTests z).2
  have hpos := hnonneg.trans_lt hra
  have hO := (htest a hpos).mpr hra
  obtain ⟨e, p, hp, he, htime⟩ := (height_end_iff d (C.chart z)).mp hh
  rw [he] at hO
  obtain ⟨u, hu⟩ := hend a hpos ha e p hp hO
  have hproj := (congrArg P he).trans hu
  refine ⟨?_, e, p, u, hp, he, hproj⟩
  rw [hproj, actualCompletedHeight_openEnd, htime]

/-- Transport high points between normal charts using their common
projection. This also identifies the fixed base of every small disk. -/
private theorem sameProjection
    (C : AdaptedNormalChart G) (P : Completion.Ambient d → Completion.Ambient d)
    (W : Set (Model 2)) (L : Model 2 → Completion.Ambient d)
    (hinj : InjOn L W)
    (hmem : ∀ w ∈ C.chart.source, baseCoordinates w ∈ W)
    (hread : ∀ w ∈ C.chart.source, P (C.chart w) = L (baseCoordinates w))
    (x : Model 2) (hx : x ∈ W) (y : Completion.Ambient d)
    (hy : y ∈ C.chart.target) (hp : P y = L x) :
    let w := C.chart.symm y
    w ∈ C.chart.source ∧ C.chart w = y ∧ baseCoordinates w = x ∧
      normalRadius w = ‖normalProjection w‖ := by
  intro w
  have hw := C.chart.map_target hy
  have he : C.chart w = y := C.chart.right_inv hy
  refine ⟨hw, he, hinj (hmem w hw) hx ?_, (coordinateTests w).2.symm⟩
  exact (hread w hw).symm.trans ((congrArg P he).trans hp)

theorem highSurfacePointsHaveArbitrarilySmallHighPuncturedFibres :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.ambientT2
  let M := Completion.Ambient d
  ∀ (D' : Completion.Surface d → AdaptedNormalChart G)
    (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
    (P : M → M) (O : ℝ → Set M)
    (L₀ : Completion.Surface d → Model 2 → M),
  0 < s →
  (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
  (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
    (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) →
  let H := actualCompletedHeight d
  (∀ a : ℝ, 0 < a → a < s / 2 →
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
    openEndMap (d := d) e p ∈ O a →
    ∃ u : UnitS3, P (openEndMap (d := d) e p) = openEndMap (d := d) e (u, p.2)) →
  ∀ V' : Set M, IsOpen V' → range (Completion.surfaceMap d) ⊆ V' →
  (∀ t, ∀ z ∈ (D' t).chart.source,
    1 < H ((D' t).chart z) →
    ∀ᶠ w in 𝓝 z, w ∈ (D' t).chart.source ∧
      1 < H ((D' t).chart w) ∧
      H (L₀ t (baseCoordinates w)) = H ((D' t).chart w) ∧
      1 < H (L₀ t (baseCoordinates w))) ∧
  (∀ t, ∀ z ∈ (D' t).chart.source,
    let x := baseCoordinates z
    let y := (D' t).chart z
    x ∈ W t ∧ P y = L₀ t x ∧
    (1 < H y → H (L₀ t x) = H y ∧ 1 < H (L₀ t x) ∧
      ∃ (e : Bool) (p : UnitS3 × Completion.PositiveTime) (u : UnitS3),
        1 < p.2.val ∧ y = openEndMap (d := d) e p ∧
        L₀ t x = openEndMap (d := d) e (u, p.2))) ∧
  ∀ t, ∀ x ∈ W t, 1 < H (L₀ t x) →
    let C := D' t
    let f := fun v : Model 2 => axisCoordinates x + normalInclusion v
    let Y := C.chart ∘ f
    C.chart (axisCoordinates x) = L₀ t x ∧
    L₀ t x ∈ V' ∧
    ∀ a : ℝ, 0 < a →
    ∃ b : ℝ, 0 < b ∧ b < a ∧ b < s / 2 ∧
      let B := Metric.closedBall (0 : Model 2) b
      IsCompact (Y '' B) ∧
      (∀ y ∈ Y '' B, y ∈ V' ∧ 1 < H y ∧ P y = L₀ t x ∧
        H y = H (L₀ t x) ∧ y ∈ O a ∧
        ∀ t', y ∈ (D' t').chart.target →
          let w := (D' t').chart.symm y
          w ∈ (D' t').chart.source ∧ baseCoordinates w ∈ W t' ∧
          L₀ t' (baseCoordinates w) = L₀ t x ∧ normalRadius w ≤ b) ∧
      (∀ z ∈ C.chart.source, baseCoordinates z = x → normalRadius z ≤ b →
        C.chart z ∈ Y '' B ∧ C.chart z ∈ V' ∧ H (C.chart z) = H (L₀ t x)) ∧
      (∀ r : ℝ, 0 < r → r ≤ b →
        ∃ z : Model 4, z ∈ C.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0) ∧
          baseCoordinates z = x ∧ normalRadius z = r ∧
          C.chart z ∈ V' ∧ 1 < H (C.chart z)) ∧
      ∃ z : Model 4, z ∈ C.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0) ∧
        baseCoordinates z = x ∧ 0 < normalRadius z ∧ normalRadius z < a ∧
        C.chart z ∈ V' ∧ 1 < H (C.chart z) ∧ P (C.chart z) = L₀ t x := by
  intro K d G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  intro M D' W s P O L₀ hs hW hid hL hsrc hread H hend V' ho hsub
  obtain ⟨_, _, _, haxis, himage, _⟩ :=
    theTubeProjectionFixesTheActualSurfaceAndReadsEachBase
      G D' W s P O L₀ hs hW hid hL hsrc hread
  have hsource (t : Completion.Surface d) (z : Model 4) (hz : z ∈ (D' t).chart.source) :
      baseCoordinates z ∈ W t ∧ normalRadius z < s / 2 := by
    rw [hsrc] at hz
    exact hz
  have htime (t : Completion.Surface d) (z : Model 4) (hz : z ∈ (D' t).chart.source)
      (hh : 1 < H ((D' t).chart z)) :=
    projectedTime P O s hend (D' t) z (hsource t z hz).2 (hread t z hz).2 hh
  constructor
  · intro t z hz hh
    have hc : ContinuousAt (H ∘ (D' t).chart) z :=
      (actualCompletedHeight_continuous d).continuousAt.comp ((D' t).chart.continuousAt hz)
    have hhigh : ∀ᶠ w in 𝓝 z, 1 < H ((D' t).chart w) :=
      hc.tendsto.eventually (lt_mem_nhds hh)
    have hnear : ∀ᶠ w in 𝓝 z, w ∈ (D' t).chart.source :=
      (D' t).chart.open_source.mem_nhds hz
    filter_upwards [hnear, hhigh] with w hw hhw
    have he : H (L₀ t (baseCoordinates w)) = H ((D' t).chart w) :=
      (congrArg H (hread t w hw).1.symm).trans (htime t w hw hhw).1
    exact ⟨hw, hhw, he, hhw.trans_eq he.symm⟩
  constructor
  · intro t z hz x y
    have hp : P y = L₀ t x := (hread t z hz).1
    refine ⟨(hsource t z hz).1, hp, ?_⟩
    intro hh
    obtain ⟨he, e, p, u, hτ, hy, hu⟩ := htime t z hz hh
    have he' : H (L₀ t x) = H y := (congrArg H hp.symm).trans he
    exact ⟨he', hh.trans_eq he'.symm, e, p, u, hτ, hy, hp.symm.trans hu⟩
  intro t x hx hh C f Y
  obtain ⟨hm, he, _, _⟩ := (haxis t).2.1 x hx
  have hv : L₀ t x ∈ V' := by
    apply hsub
    exact ⟨surfaceChart d t x, (congrFun (hL t) x).symm⟩
  refine ⟨he, hv, ?_⟩
  intro a ha
  obtain ⟨b, hb, hsmall, hdisk⟩ :=
    highDisk C x V' ho hm (by rw [show C.chart (axisCoordinates x) = L₀ t x from he]; exact hv)
      (by rw [show C.chart (axisCoordinates x) = L₀ t x from he]; exact hh)
      (min a (s / 2)) (lt_min ha (half_pos hs))
  obtain ⟨hba, hbs⟩ := lt_min_iff.mp hsmall
  refine ⟨b, hb, hba, hbs, ?_⟩
  intro B
  obtain ⟨_, hcompact, hiff⟩ := himage t x hx b hbs
  have hdata (y : M) (hy : y ∈ Y '' B) :
      y ∈ V' ∧ 1 < H y ∧ P y = L₀ t x ∧ H y = H (L₀ t x) ∧ y ∈ O a ∧
      ∀ t', y ∈ (D' t').chart.target →
        let w := (D' t').chart.symm y
        w ∈ (D' t').chart.source ∧ baseCoordinates w ∈ W t' ∧
        L₀ t' (baseCoordinates w) = L₀ t x ∧ normalRadius w ≤ b := by
    obtain ⟨ht, hp, hr⟩ := (hiff y).mp hy
    obtain ⟨hw, heq, _, _⟩ :=
      sameProjection C P (W t) (L₀ t) (haxis t).1
        (fun w hw => (hsource t w hw).1) (fun w hw => (hread t w hw).1) x hx y ht hp
    let z := C.chart.symm y
    have hnear : y ∈ V' ∧ 1 < H y := by
      obtain ⟨v, hv', rfl⟩ := hy
      have hnorm : ‖v‖ ≤ b := by simpa [B, Metric.mem_closedBall] using hv'
      exact (hdisk v hnorm).2
    have hytime : H y = H (L₀ t x) := by
      have hyh : 1 < H (C.chart z) := by rw [show C.chart z = y from heq]; exact hnear.2
      have he' : H (P (C.chart z)) = H (C.chart z) := (htime t z hw hyh).1
      rw [show C.chart z = y from heq, hp] at he'
      exact he'.symm
    have hlevel (c : ℝ) (hc : 0 < c) (hbc : b < c) : y ∈ O c := by
      have h := ((hread t z hw).2 c hc).mpr (hr.trans_lt hbc)
      have hm' : C.chart z ∈ O c := h
      rw [show C.chart z = y from heq] at hm'
      exact hm'
    refine ⟨hnear.1, hnear.2, hp, hytime, hlevel a ha hba, ?_⟩
    intro t' ht' w
    have hw' := (D' t').chart.map_target ht'
    have hread' := hread t' w hw'
    have he' : (D' t').chart w = y := (D' t').chart.right_inv ht'
    rw [he'] at hread'
    refine ⟨hw', (hsource t' w hw').1, hread'.1.symm.trans hp, ?_⟩
    by_contra! hgt
    have hpos := hb.trans hgt
    exact (lt_irrefl _) ((hread'.2 _ hpos).mp (hlevel _ hpos hgt))
  refine ⟨hcompact, hdata, ?_, prescribedRadius C x V' b hdisk, ?_⟩
  · intro z hz hbase hr
    have hy : C.chart z ∈ Y '' B := by
      apply (hiff _).mpr
      refine ⟨C.chart.map_source hz, (hread t z hz).1.trans (congrArg (L₀ t) hbase), ?_⟩
      change normalRadius (C.chart.symm (C.chart z)) ≤ b
      rw [C.chart.left_inv hz]
      exact hr
    have h := hdata _ hy
    exact ⟨hy, h.1, h.2.2.2.1⟩
  · obtain ⟨z, hz, hn, hbase, hr, hV, hH⟩ :=
      prescribedRadius C x V' b hdisk b hb le_rfl
    exact ⟨z, hz, hn, hbase, hb.trans_eq hr.symm, hr.trans_lt hba, hV, hH,
      (hread t z hz).1.trans (congrArg (L₀ t) hbase)⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.ambientT2
  let M := Completion.Ambient d
  ∀ (D' : Completion.Surface d → AdaptedNormalChart G)
    (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
    (P : M → M) (O : ℝ → Set M)
    (L₀ : Completion.Surface d → Model 2 → M),
  0 < s →
  (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
  (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
    (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) →
  let H := actualCompletedHeight d
  (∀ a : ℝ, 0 < a → a < s / 2 →
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
    openEndMap (d := d) e p ∈ O a →
    ∃ u : UnitS3, P (openEndMap (d := d) e p) = openEndMap (d := d) e (u, p.2)) →
  ∀ V' : Set M, IsOpen V' → range (Completion.surfaceMap d) ⊆ V' →
  (∀ t, ∀ z ∈ (D' t).chart.source,
    1 < H ((D' t).chart z) →
    ∀ᶠ w in 𝓝 z, w ∈ (D' t).chart.source ∧
      1 < H ((D' t).chart w) ∧
      H (L₀ t (baseCoordinates w)) = H ((D' t).chart w) ∧
      1 < H (L₀ t (baseCoordinates w))) ∧
  (∀ t, ∀ z ∈ (D' t).chart.source,
    let x := baseCoordinates z
    let y := (D' t).chart z
    x ∈ W t ∧ P y = L₀ t x ∧
    (1 < H y → H (L₀ t x) = H y ∧ 1 < H (L₀ t x) ∧
      ∃ (e : Bool) (p : UnitS3 × Completion.PositiveTime) (u : UnitS3),
        1 < p.2.val ∧ y = openEndMap (d := d) e p ∧
        L₀ t x = openEndMap (d := d) e (u, p.2))) ∧
  ∀ t, ∀ x ∈ W t, 1 < H (L₀ t x) →
    let C := D' t
    let f := fun v : Model 2 => axisCoordinates x + normalInclusion v
    let Y := C.chart ∘ f
    C.chart (axisCoordinates x) = L₀ t x ∧
    L₀ t x ∈ V' ∧
    ∀ a : ℝ, 0 < a →
    ∃ b : ℝ, 0 < b ∧ b < a ∧ b < s / 2 ∧
      let B := Metric.closedBall (0 : Model 2) b
      IsCompact (Y '' B) ∧
      (∀ y ∈ Y '' B, y ∈ V' ∧ 1 < H y ∧ P y = L₀ t x ∧
        H y = H (L₀ t x) ∧ y ∈ O a ∧
        ∀ t', y ∈ (D' t').chart.target →
          let w := (D' t').chart.symm y
          w ∈ (D' t').chart.source ∧ baseCoordinates w ∈ W t' ∧
          L₀ t' (baseCoordinates w) = L₀ t x ∧ normalRadius w ≤ b) ∧
      (∀ z ∈ C.chart.source, baseCoordinates z = x → normalRadius z ≤ b →
        C.chart z ∈ Y '' B ∧ C.chart z ∈ V' ∧ H (C.chart z) = H (L₀ t x)) ∧
      (∀ r : ℝ, 0 < r → r ≤ b →
        ∃ z : Model 4, z ∈ C.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0) ∧
          baseCoordinates z = x ∧ normalRadius z = r ∧
          C.chart z ∈ V' ∧ 1 < H (C.chart z)) ∧
      ∃ z : Model 4, z ∈ C.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0) ∧
        baseCoordinates z = x ∧ 0 < normalRadius z ∧ normalRadius z < a ∧
        C.chart z ∈ V' ∧ 1 < H (C.chart z) ∧ P (C.chart z) = L₀ t x := highSurfacePointsHaveArbitrarilySmallHighPuncturedFibres

end KnotHolonomy.ProofExecution20261113.OriginalHighSurfacePointsHaveArbitrarilySmallHighPuncturedFibres
