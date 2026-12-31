import KnotHolonomy.ProofExecution20261113.OriginalProjectionPreservesHighTimeAndSideOnTheEntireTube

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
open OriginalTheSameTubeRadiusReadsEveryPhysicalNormalVector

open OriginalEveryTubeChartContainsExactlyTheFibersAboveItsBase
open OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotTubeMap
open OriginalProjectionPreservesHighTimeAndSideOnTheEntireTube

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCompactLowAxisControlsUniformSmallTubeNeighborhoods

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/-- A product neighborhood at the center is taken in ordinary coordinates.
Its base and normal sizes are allowed to depend on both the point and chart. -/
private theorem chartBox (C : AdaptedNormalChart G)
    (U : Set (Completion.Ambient d)) (ho : IsOpen U)
    (x : Model 2) (hx : axisCoordinates x ∈ C.chart.source)
    (hu : C.chart (axisCoordinates x) ∈ U) :
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧
      ∀ b ∈ Metric.ball x δ, ∀ v : Model 2, ‖v‖ ≤ r →
        axisCoordinates b + normalInclusion v ∈ C.chart.source ∧
        C.chart (axisCoordinates b + normalInclusion v) ∈ U := by
  have hc (i : Fin 2) : Continuous (fun z : Model 2 => z i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i
  have ha : Continuous axisCoordinates := by
    unfold axisCoordinates
    exact ((hc 0).smul continuous_const).add ((hc 1).smul continuous_const)
  let f := fun p : Model 2 × Model 2 => axisCoordinates p.1 + normalInclusion p.2
  have hf : Continuous f :=
    (ha.comp continuous_fst).add (normalInclusion.continuous.comp continuous_snd)
  have h0 : f (x, 0) = axisCoordinates x := by
    change axisCoordinates x + normalInclusion 0 = _
    rw [map_zero, add_zero]
  have hm : C.chart.source ∩ C.chart ⁻¹' U ∈ 𝓝 (f (x, 0)) := by
    rw [h0]
    exact inter_mem (C.chart.open_source.mem_nhds hx)
      ((C.chart.continuousOn.continuousAt (C.chart.open_source.mem_nhds hx))
        (ho.mem_nhds hu))
  have hp : f ⁻¹' (C.chart.source ∩ C.chart ⁻¹' U) ∈ 𝓝 (x, (0 : Model 2)) :=
    hf.continuousAt hm
  obtain ⟨B, hB, V, hV, hprod⟩ := mem_nhds_prod_iff.mp hp
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp hB
  obtain ⟨ε, hε, hv⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨δ, ε / 2, hδ, half_pos hε, ?_⟩
  intro b hb v h
  have hv' : v ∈ Metric.ball (0 : Model 2) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    exact h.trans_lt (half_lt_self hε)
  exact hprod (show (b, v) ∈ B ×ˢ V from ⟨hd hb, hv hv'⟩)

/-- Pull the base ball back to the target. Its inverse chart is only
used where it is continuous. -/
private theorem targetPatch (C : AdaptedNormalChart G)
    (z : Completion.Ambient d) (hz : z ∈ C.chart.target)
    (δ : ℝ) (hδ : 0 < δ) :
    let b := fun y => baseCoordinates (C.chart.symm y)
    C.chart.target ∩ b ⁻¹' Metric.ball (b z) δ ∈ 𝓝 z := by
  have hc (i : Fin 4) : Continuous (fun w : Model 4 => w i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i
  have hb : Continuous baseCoordinates := by
    unfold baseCoordinates
    exact ((hc 0).smul continuous_const).add ((hc 1).smul continuous_const)
  have ht := C.chart.open_target.mem_nhds hz
  have hinv : ContinuousAt C.chart.symm z := C.chart.symm.continuousOn.continuousAt ht
  have hcomp : ContinuousAt (baseCoordinates ∘ C.chart.symm) z :=
    hb.continuousAt.comp hinv
  exact inter_mem ht (hcomp (Metric.ball_mem_nhds _ hδ))

/-- Transfer from an axis patch to the original point by saturation.
Both inverse coordinates are computed in the chart of the axis point. -/
private theorem localRadius
    (C : AdaptedNormalChart G) (W : Set (Model 2))
    (L : Model 2 → Completion.Ambient d)
    (Ω U : Set (Completion.Ambient d))
    (P : Completion.Ambient d → Completion.Ambient d)
    (R : Completion.Ambient d → ℝ)
    (ho : IsOpen U)
    (hfix : ∀ z ∈ range (Completion.surfaceMap d), P z = z)
    (hsat : ∀ y ∈ Ω, y ∈ C.chart.target ↔ P y ∈ L '' W)
    (haxis : ∀ x ∈ W, axisCoordinates x ∈ C.chart.source ∧
      C.chart (axisCoordinates x) = L x)
    (hbase : ∀ y ∈ C.chart.target,
      baseCoordinates (C.chart.symm y) ∈ W ∧
      P y = L (baseCoordinates (C.chart.symm y)) ∧
      (∀ x ∈ W, P y = L x ↔ baseCoordinates (C.chart.symm y) = x))
    (hr : ∀ y ∈ C.chart.target, R y = normalRadius (C.chart.symm y))
    (hsplit : ∀ w, axisCoordinates (baseCoordinates w) +
      normalInclusion (normalProjection w) = w ∧ ‖normalProjection w‖ = normalRadius w)
    (z : Completion.Ambient d) (hz : z ∈ C.chart.target)
    (hzs : z ∈ range (Completion.surfaceMap d)) (hzu : z ∈ U)
    (hproj : ∀ y ∈ Ω, P y ∈ range (Completion.surfaceMap d)) :
    ∃ V ∈ 𝓝 z, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Ω, P y ∈ V → R y ≤ r → y ∈ U := by
  let b := fun y => baseCoordinates (C.chart.symm y)
  obtain ⟨hx, he, _⟩ := hbase z hz
  obtain ⟨hs, he'⟩ := haxis _ hx
  have hu : C.chart (axisCoordinates (b z)) ∈ U := by
    change C.chart (axisCoordinates (baseCoordinates (C.chart.symm z))) ∈ U
    rw [he', ← he, hfix z hzs]
    exact hzu
  obtain ⟨δ, r, hδ, hpos, hbox⟩ := chartBox C U ho (b z) hs hu
  refine ⟨C.chart.target ∩ b ⁻¹' Metric.ball (b z) δ,
    targetPatch C z hz δ hδ, r, hpos, ?_⟩
  intro y hy hp hle
  obtain ⟨hw, hp', _⟩ := hbase (P y) hp.1
  rw [hfix _ (hproj y hy)] at hp'
  have ht := (hsat y hy).mpr ⟨b (P y), hw, hp'.symm⟩
  have hb : b y = b (P y) := ((hbase y ht).2.2 _ hw).mp hp'
  have hm : b y ∈ Metric.ball (b z) δ := by
    rw [hb]
    exact hp.2
  obtain ⟨hrec, hn⟩ := hsplit (C.chart.symm y)
  have hv : ‖normalProjection (C.chart.symm y)‖ ≤ r := by
    rw [hn, ← hr y ht]
    exact hle
  have h := (hbox _ hm _ hv).2
  change C.chart (axisCoordinates (baseCoordinates (C.chart.symm y)) +
    normalInclusion (normalProjection (C.chart.symm y))) ∈ U at h
  rwa [hrec, C.chart.right_inv ht] at h

/-- Include an initial positive upper bound in the induction. This
also gives a radius for an empty compact set. -/
private theorem finiteRadius {ι : Type*} (r : ι → ℝ) (h : ∀ i, 0 < r i)
    (b : ℝ) (hb : 0 < b) (F : Finset ι) :
    ∃ a : ℝ, 0 < a ∧ a < b ∧ ∀ i ∈ F, a ≤ r i := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨b / 2, half_pos hb, half_lt_self hb, by simp⟩
  | @insert i F _ ih =>
    obtain ⟨a, ha, hab, hf⟩ := ih
    refine ⟨min a (r i), lt_min ha (h i), (min_le_left _ _).trans_lt hab, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hf j hj)

private theorem compactRadius {X : Type*} [TopologicalSpace X]
    (Ω C U : Set X) (P : X → X) (R : X → ℝ)
    (b : ℝ) (hb : 0 < b) (hk : IsCompact C)
    (h : ∀ z ∈ C, ∃ V ∈ 𝓝 z, ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ Ω, P y ∈ V → R y ≤ r → y ∈ U) :
    ∃ r : ℝ, 0 < r ∧ r < b ∧ ∀ y ∈ Ω, P y ∈ C → R y ≤ r → y ∈ U := by
  classical
  have hsub (z : C) := h z.val z.property
  choose V hv r hr hrad using hsub
  obtain ⟨F, hcov⟩ := hk.elim_nhds_subcover' (fun z hz => V ⟨z, hz⟩)
    (fun z hz => hv ⟨z, hz⟩)
  obtain ⟨a, ha, hab, hf⟩ := finiteRadius r hr b hb F
  refine ⟨a, ha, hab, ?_⟩
  intro y hy hp hle
  obtain ⟨i, hi, hm⟩ := mem_iUnion₂.mp (hcov hp)
  exact hrad i y hy hm (hle.trans (hf i hi))

private theorem projectedLevel (G : Completion.Geometry d)
    (Ω : Set (Completion.Ambient d))
    (P : Completion.Ambient d → Completion.Ambient d)
    (hfix : ∀ z ∈ range (Completion.surfaceMap d), P z = z)
    (hsub : range (Completion.surfaceMap d) ⊆ Ω)
    (hproj : ∀ y ∈ Ω, P y ∈ range (Completion.surfaceMap d))
    (T : ℝ) (hT : 1 ≤ T)
    (he : Ω ∩ {y | actualCompletedHeight d y ≤ T} =
      Ω ∩ P ⁻¹' {y | actualCompletedHeight d y ≤ T}) :
    let A := Ω ∩ {y | actualCompletedHeight d y ≤ T}
    P '' A = {y | actualCompletedHeight d y ≤ T} ∩ range (Completion.surfaceMap d) ∧
      IsCompact (P '' A) := by
  intro A
  have heq : P '' A = {y | actualCompletedHeight d y ≤ T} ∩
      range (Completion.surfaceMap d) := by
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      have hm : y ∈ Ω ∩ P ⁻¹' {z | actualCompletedHeight d z ≤ T} := he ▸
        (show y ∈ Ω ∩ {z | actualCompletedHeight d z ≤ T} from hy)
      exact ⟨hm.2, hproj y hy.1⟩
    · intro z hz
      exact ⟨z, ⟨hsub hz.2, hz.1⟩, hfix z hz.2⟩
  refine ⟨heq, ?_⟩
  rw [heq]
  exact (actualCompletedHeight_sublevel_isCompact d T
    (zero_le_one.trans hT)).inter_right G.surfaceClosed

theorem theCompactLowAxisControlsUniformSmallTubeNeighborhoods :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.ambientT2
  let M := Completion.Ambient d
  ∀ (D' : Completion.Surface d → AdaptedNormalChart G)
    (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
    (P : M → M) (O : ℝ → Set M)
    (L₀ : Completion.Surface d → Model 2 → M),
  let Ω := ⋃ t, (D' t).chart.target
  0 < s →
  (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
  (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
    (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) →
  (∀ a : ℝ, 0 < a → a < s / 2 →
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
    let k := ASDGeometry.endKnot (K := K) e
    let y := openEndMap (d := d) e p
    (y ∈ O a ↔ ∃ w : Source, ‖w.2‖ < a ∧ tubeMap k w = p.1) ∧
    (y ∈ O a → ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
      tubeMap k w = p.1 ∧ P y = openEndMap (d := d) e (k w.1, p.2))) →
  let H := actualCompletedHeight d
  let sigmaSet := range (Completion.surfaceMap d)
  let A := fun T : ℝ => Ω ∩ {y | H y ≤ T}
  P '' A 1 = {y | H y ≤ 1} ∩ sigmaSet ∧
  IsCompact (P '' A 1) ∧
  (∀ T : ℝ, 1 ≤ T → P '' A T = {y | H y ≤ T} ∩ sigmaSet ∧ IsCompact (P '' A T)) ∧
  ∃ R₀ : M → ℝ,
    ContinuousOn R₀ Ω ∧
    (∀ y ∈ Ω, 0 ≤ R₀ y ∧ R₀ y < s / 2 ∧ (R₀ y = 0 ↔ y ∈ sigmaSet)) ∧
    (∀ t, ∀ y ∈ (D' t).chart.target, R₀ y = normalRadius ((D' t).chart.symm y)) ∧
    (∀ y ∈ Ω, ∀ a : ℝ, 0 < a → (y ∈ O a ↔ R₀ y < a)) ∧
    (∀ U : Set M, IsOpen U → sigmaSet ⊆ U →
      ∃ r : ℝ, 0 < r ∧ r < s / 2 ∧
        ∀ y ∈ Ω, H y ≤ 1 → R₀ y ≤ r → y ∈ U) ∧
    (∀ (T : ℝ), 1 ≤ T → ∀ U : Set M, IsOpen U → P '' A T ⊆ U →
      ∃ r : ℝ, 0 < r ∧ r < s / 2 ∧
        (∀ y ∈ A T, R₀ y ≤ r → y ∈ U) ∧
        (∀ y ∈ A T, y ∈ O r → y ∈ U) ∧
        ∀ R : M → ℝ,
          (∀ t, ∀ y ∈ (D' t).chart.target, R y = normalRadius ((D' t).chart.symm y)) →
          ∀ y ∈ A T, R y ≤ r → y ∈ U) ∧
    ∀ C : Set M, IsCompact C → C ⊆ sigmaSet →
      ∀ U : Set M, IsOpen U → C ⊆ U →
        ∃ r : ℝ, 0 < r ∧ r < s / 2 ∧
          ∀ y ∈ Ω, P y ∈ C → R₀ y ≤ r → y ∈ U := by
  intro K d G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  intro M D' W s P O L₀ Ω hs hW hid hL hsrc hread hend
  let H := actualCompletedHeight d
  let sigmaSet := range (Completion.surfaceMap d)
  let A := fun T : ℝ => Ω ∩ {y | H y ≤ T}
  obtain ⟨_, _, _, _, _, hlevels, _⟩ :=
    projectionPreservesHighTimeAndSideOnTheEntireTube
      G D' W s P O L₀ hs hW hid hL hsrc hread hend
  obtain ⟨hsat, _⟩ := everyTubeChartContainsExactlyTheFibersAboveItsBase
    G D' W s P O L₀ hs hW hid hL hsrc hread
  obtain ⟨hfix, hsurf, himage, hchart, _, hsplit⟩ :=
    theTubeProjectionFixesTheActualSurfaceAndReadsEachBase
      G D' W s P O L₀ hs hW hid hL hsrc hread
  obtain ⟨_, R₀, hc, hb, hr, htest, _⟩ :=
    theSameTubeRadiusReadsEveryPhysicalNormalVector G D' W s O hsurf hsrc
      (fun t w hw => (hread t w hw).2)
  have hf : ∀ z ∈ sigmaSet, P z = z := by
    rintro _ ⟨p, rfl⟩
    exact hfix p
  have hp (y : M) (hy : y ∈ Ω) : P y ∈ sigmaSet := by
    change P y ∈ range (Completion.surfaceMap d)
    rw [← himage]
    exact ⟨y, hy, rfl⟩
  have hlevel (T : ℝ) (hT : 1 ≤ T) :
      P '' A T = {y | H y ≤ T} ∩ sigmaSet ∧ IsCompact (P '' A T) :=
    projectedLevel G Ω P hf hsurf hp T hT (hlevels T hT)
  have hgeneral (C : Set M) (hk : IsCompact C) (hsu : C ⊆ sigmaSet)
      (U : Set M) (ho : IsOpen U) (hu : C ⊆ U) :
      ∃ r : ℝ, 0 < r ∧ r < s / 2 ∧ ∀ y ∈ Ω, P y ∈ C → R₀ y ≤ r → y ∈ U := by
    apply compactRadius Ω C U P R₀ _ (half_pos hs) hk
    intro z hz
    have hzs := hsu hz
    obtain ⟨t, ht⟩ := mem_iUnion.mp (hsurf hzs)
    refine localRadius (D' t) (W t) (L₀ t) Ω U P R₀ ho hf (hsat t) ?_
      (hchart t).2.2.1 (hr t) ?_ z ht hzs (hu hz) hp
    · intro x hx
      obtain ⟨hm, he, _⟩ := (hchart t).2.1 x hx
      exact ⟨hm, he⟩
    · intro w
      exact ⟨(hsplit w).1, (hsplit w).2.1⟩
  have haxis (T : ℝ) : P '' A T ⊆ sigmaSet := by
    rintro _ ⟨y, hy, rfl⟩
    exact hp y hy.1
  obtain ⟨he, hk⟩ := hlevel 1 le_rfl
  refine ⟨he, hk, hlevel, R₀, hc, hb, hr, htest, ?_, ?_, hgeneral⟩
  · intro U ho hu
    obtain ⟨r, hpos, hrs, hrad⟩ :=
      hgeneral _ hk (haxis 1) U ho ((haxis 1).trans hu)
    refine ⟨r, hpos, hrs, ?_⟩
    intro y hy hh
    exact hrad y hy ⟨y, ⟨hy, hh⟩, rfl⟩
  · intro T hT U ho hu
    obtain ⟨r, hpos, hrs, hrad⟩ :=
      hgeneral _ (hlevel T hT).2 (haxis T) U ho hu
    have hm (y : M) (hy : y ∈ A T) : R₀ y ≤ r → y ∈ U :=
      hrad y hy.1 ⟨y, hy, rfl⟩
    refine ⟨r, hpos, hrs, hm, ?_, ?_⟩
    · intro y hy hy'
      exact hm y hy ((htest y hy.1 r hpos).mp hy').le
    · intro R hR y hy hle
      obtain ⟨t, ht⟩ := mem_iUnion.mp hy.1
      apply hm y hy
      rwa [hr t y ht, ← hR t y ht]

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.ambientT2
  let M := Completion.Ambient d
  ∀ (D' : Completion.Surface d → AdaptedNormalChart G)
    (W : Completion.Surface d → Set (Model 2)) (s : ℝ)
    (P : M → M) (O : ℝ → Set M)
    (L₀ : Completion.Surface d → Model 2 → M),
  let Ω := ⋃ t, (D' t).chart.target
  0 < s →
  (∀ t, (surfaceChart d t).symm t ∈ W t ∧ W t ⊆ (surfaceChart d t).source) →
  (∀ a : ℝ, 0 < a → a < s / 2 → EqOn (P ∘ P) P (O a)) →
  (∀ t, L₀ t = Completion.surfaceMap d ∘ surfaceChart d t) →
  (∀ t, (D' t).chart.source =
    {w | baseCoordinates w ∈ W t ∧ normalRadius w < s / 2}) →
  (∀ t, ∀ w ∈ (D' t).chart.source,
    P ((D' t).chart w) = L₀ t (baseCoordinates w) ∧
    (∀ a : ℝ, 0 < a → ((D' t).chart w ∈ O a ↔ normalRadius w < a))) →
  (∀ a : ℝ, 0 < a → a < s / 2 →
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
    let k := ASDGeometry.endKnot (K := K) e
    let y := openEndMap (d := d) e p
    (y ∈ O a ↔ ∃ w : Source, ‖w.2‖ < a ∧ tubeMap k w = p.1) ∧
    (y ∈ O a → ∃ w : Source, w ∈ (tubeDomainOpen k : Set Source) ∧
      tubeMap k w = p.1 ∧ P y = openEndMap (d := d) e (k w.1, p.2))) →
  let H := actualCompletedHeight d
  let sigmaSet := range (Completion.surfaceMap d)
  let A := fun T : ℝ => Ω ∩ {y | H y ≤ T}
  P '' A 1 = {y | H y ≤ 1} ∩ sigmaSet ∧
  IsCompact (P '' A 1) ∧
  (∀ T : ℝ, 1 ≤ T → P '' A T = {y | H y ≤ T} ∩ sigmaSet ∧ IsCompact (P '' A T)) ∧
  ∃ R₀ : M → ℝ,
    ContinuousOn R₀ Ω ∧
    (∀ y ∈ Ω, 0 ≤ R₀ y ∧ R₀ y < s / 2 ∧ (R₀ y = 0 ↔ y ∈ sigmaSet)) ∧
    (∀ t, ∀ y ∈ (D' t).chart.target, R₀ y = normalRadius ((D' t).chart.symm y)) ∧
    (∀ y ∈ Ω, ∀ a : ℝ, 0 < a → (y ∈ O a ↔ R₀ y < a)) ∧
    (∀ U : Set M, IsOpen U → sigmaSet ⊆ U →
      ∃ r : ℝ, 0 < r ∧ r < s / 2 ∧
        ∀ y ∈ Ω, H y ≤ 1 → R₀ y ≤ r → y ∈ U) ∧
    (∀ (T : ℝ), 1 ≤ T → ∀ U : Set M, IsOpen U → P '' A T ⊆ U →
      ∃ r : ℝ, 0 < r ∧ r < s / 2 ∧
        (∀ y ∈ A T, R₀ y ≤ r → y ∈ U) ∧
        (∀ y ∈ A T, y ∈ O r → y ∈ U) ∧
        ∀ R : M → ℝ,
          (∀ t, ∀ y ∈ (D' t).chart.target, R y = normalRadius ((D' t).chart.symm y)) →
          ∀ y ∈ A T, R y ≤ r → y ∈ U) ∧
    ∀ C : Set M, IsCompact C → C ⊆ sigmaSet →
      ∀ U : Set M, IsOpen U → C ⊆ U →
        ∃ r : ℝ, 0 < r ∧ r < s / 2 ∧
          ∀ y ∈ Ω, P y ∈ C → R₀ y ≤ r → y ∈ U := theCompactLowAxisControlsUniformSmallTubeNeighborhoods

end KnotHolonomy.ProofExecution20261113.OriginalTheCompactLowAxisControlsUniformSmallTubeNeighborhoods
