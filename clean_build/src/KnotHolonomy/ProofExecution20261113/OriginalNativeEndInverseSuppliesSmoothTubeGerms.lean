import KnotHolonomy.ProofExecution20261113.OriginalHighTubePointsReadTheirNativeEndCoordinates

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
open KnotHolonomy.Dots.Development.ReferenceConnection
open ASDGeometry
open OriginalHighTubePointsReadTheirNativeEndCoordinates

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeEndInverseSuppliesSmoothTubeGerms

-- Off-axis membership is open in the original ordered coordinates.
private theorem offAxis (z : Model 4) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    ∀ᶠ u in 𝓝 z, ¬ (u 2 = 0 ∧ u 3 = 0) := by
  have h₂ : IsClosed {u : Model 4 | u 2 = 0} :=
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) (2 : Fin 4)) continuous_const
  have h₃ : IsClosed {u : Model 4 | u 3 = 0} :=
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) (3 : Fin 4)) continuous_const
  exact (h₂.inter h₃).isOpen_compl.mem_nhds hn

private theorem openEndWindow {K : Representative} (d : ImmersedDisk K)
    (e : Bool) (C : AdaptedNormalChart (CompletionGeometryAssembly.geometryData d))
    (z : Model 4) (Y : Model 4 → UnitS3 × Completion.PositiveTime)
    (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
    (hY : MDifferentiableAt 𝓘(ℝ, Model 4) Completion.ambientEndModel Y z)
    (ht : 1 / 2 < (Y z).2.val)
    (he : openEndMap (d := d) e ∘ Y =ᶠ[𝓝 z] C.chart) :
    ∀ᶠ u in 𝓝 z, u ∈ C.chart.source ∧ 1 / 2 < (Y u).2.val ∧
      openEndMap (d := d) e (Y u) = C.chart u ∧
      openEndMap (d := d) e (Y u) ∉ range (Completion.surfaceMap d) := by
  have hc : ContinuousAt (fun u => (Y u).2.val) z :=
    continuous_subtype_val.continuousAt.comp hY.continuousAt.snd
  have ht' : ∀ᶠ u in 𝓝 z, 1 / 2 < (Y u).2.val := hc.eventually (lt_mem_nhds ht)
  filter_upwards [C.chart.open_source.mem_nhds hz, offAxis z hn, he, ht'] with u hu hu' he' ht''
  change openEndMap (d := d) e (Y u) = C.chart u at he'
  refine ⟨hu, ht'', he', ?_⟩
  rw [he']
  exact fun h => hu' ((C.surface_iff u hu).mp h)

-- Choose a global representative of the local spatial map. Outside the
-- open preimage of the complement the chosen value has no geometric use.
set_option maxHeartbeats 900000 in
private theorem spatialLift
    (k : Representative) (x : Model 4) (Y : Model 4 → UnitS3 × Completion.PositiveTime)
    (hY : MDifferentiableAt 𝓘(ℝ, Model 4) Completion.ambientEndModel Y x)
    (q : KnotHolonomy.Family.KnotComplement.Complement k)
    (hq : q.val = (Y x).1) :
    ∃ c : Model 4 → KnotHolonomy.Family.KnotComplement.Complement k,
      c x = q ∧ (Subtype.val ∘ c) =ᶠ[𝓝 x] Prod.fst ∘ Y ∧
      MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 3) c x := by
  classical
  let U := KnotHolonomy.Family.KnotComplement.complementOpen k
  let c : Model 4 → U := fun y =>
    if h : (Y y).1 ∈ U then ⟨(Y y).1, h⟩ else q
  have hx : (Y x).1 ∈ U := hq ▸ q.property
  have hc : c x = q := by
    apply Subtype.ext
    simp only [c, dite_eq_left hx]
    exact hq.symm
  have hπ : MDifferentiableAt Completion.ambientEndModel (𝓡 3)
      (Prod.fst : UnitS3 × Completion.PositiveTime → UnitS3) (Y x) :=
    mdifferentiableAt_fst
  have hs := hπ.comp x hY
  have he : Subtype.val ∘ c =ᶠ[𝓝 x] Prod.fst ∘ Y := by
    filter_upwards [hs.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds hx)] with y hy
    change (Y y).1 ∈ U at hy
    change (c y).val = (Y y).1
    simp only [c, dite_eq_left hy]
  have hval : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 3) (Subtype.val ∘ c) x :=
    hs.congr_of_eventuallyEq he
  have hd : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 3) c x :=
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
      (P := DifferentiableWithinAtProp 𝓘(ℝ, Model 4) (𝓡 3)) (U := U) c univ x).mp hval
  exact ⟨c, hc, he, hd⟩

-- Only the genuine inverse on the open punctured tube is differentiated.
-- The second coordinate of Y supplies time on either side.
set_option maxHeartbeats 900000 in
private theorem inverseRegularity
    (k : Representative) (z : Model 4) (Y : Model 4 → UnitS3 × Completion.PositiveTime)
    (hY : MDifferentiableAt 𝓘(ℝ, Model 4) Completion.ambientEndModel Y z)
    (c : Model 4 → KnotHolonomy.Family.KnotComplement.Complement k)
    (hc : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 3) c z)
    (hm : c z ∈ puncturedTube k) :
    let w := tubeInverse k ∘ c
    MDifferentiableAt 𝓘(ℝ, Model 4) Completion.surfaceEndModel
      (fun u => ((w u).1, (Y u).2)) z ∧
    DifferentiableAt ℝ (fun u => ASDGeometry.normalInclusion (w u).2) z := by
  intro w
  have hw : MDifferentiableAt 𝓘(ℝ, Model 4) sourceModel w z :=
    ((tubeInverse_contMDiffAt k hm).mdifferentiableAt (by simp)).comp z hc
  have h₁ : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 1) (Prod.fst ∘ w) z :=
    (mdifferentiableAt_fst (I := 𝓡 1) (I' := 𝓘(ℝ, Model 2))).comp z hw
  have h₂ : MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 2) (Prod.snd ∘ w) z :=
    (mdifferentiableAt_snd (I := 𝓡 1) (I' := 𝓘(ℝ, Model 2))).comp z hw
  have ht : MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, ℝ) (Prod.snd ∘ Y) z :=
    (mdifferentiableAt_snd (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ))).comp z hY
  exact ⟨h₁.prodMk ht, ASDGeometry.normalInclusion.differentiableAt.comp z h₂.differentiableAt⟩

private theorem projectIncluded (v : Model 2) :
    ASDGeometry.normalProjection (ASDGeometry.normalInclusion v) = v := by
  have hi : ASDGeometry.normalInclusion v 2 = v 0 ∧ ASDGeometry.normalInclusion v 3 = v 1 := by
    simp [ASDGeometry.normalInclusion, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]
  have hp (u : Model 4) : ASDGeometry.normalProjection u 0 = u 2 ∧
      ASDGeometry.normalProjection u 1 = u 3 := by
    simp [ASDGeometry.normalProjection, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]
  ext i
  fin_cases i
  · exact (hp _).1.trans hi.1
  · exact (hp _).2.trans hi.2

-- Equality in the total space first identifies the bases. Pulling
-- the chart vector back to that base allows ordinary fibre injectivity.
set_option maxHeartbeats 900000 in
private theorem compareFrames :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  ∀ (a b : Completion.Surface d) (e : Bool) (p : Circle × Completion.PositiveTime)
    (v u : Model 2),
    (⟨endSurface d e p, endNormalFrame d e p v⟩ : NormalTotal d) =
      ⟨b, normalVector d a b u⟩ →
    endSurface d e p = b ∧
    v = (endNormalFrame d e p).symm (normalVector d a (endSurface d e p) u) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro a b e p v u he
  have hb : endSurface d e p = b :=
    congrArg (TotalSpace.proj : NormalTotal d → Completion.Surface d) he
  subst b
  have hv : endNormalFrame d e p v = normalVector d a (endSurface d e p) u :=
    (TotalSpace.mk_injective (F := Model 2) (E := CompletedNormalFiber d)
      (endSurface d e p)) he
  exact ⟨rfl, by rw [← hv, ContinuousLinearEquiv.symm_apply_apply]⟩

-- Apply the pointwise identification throughout one common window.
-- This formulation leaves the lift totalized arbitrarily elsewhere.
set_option maxHeartbeats 900000 in
private theorem coordinateGerm :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (s : ℝ) (a : Completion.Surface d) (e : Bool) (C : AdaptedNormalChart G)
    (z : Model 4) (Y : Model 4 → UnitS3 × Completion.PositiveTime),
    let k := endKnot (K := K) e
    ∀ c : Model 4 → KnotHolonomy.Family.KnotComplement.Complement k,
    (Subtype.val ∘ c) =ᶠ[𝓝 z] Prod.fst ∘ Y →
    (∀ᶠ u in 𝓝 z, u ∈ C.chart.source ∧ 1 / 2 < (Y u).2.val ∧
      openEndMap (d := d) e (Y u) = C.chart u ∧
      openEndMap (d := d) e (Y u) ∉ range (Completion.surfaceMap d)) →
    (∀ u ∈ C.chart.source,
      let b := surfaceChart d a (ASDGeometry.baseCoordinates u)
      C.chart u ∈ T.target ∧ q (T.symm (C.chart u)) < s ^ 2 ∧
      T.symm (C.chart u) = ⟨b, normalVector d a b (ASDGeometry.normalProjection u)⟩) →
    (∀ P : UnitS3 × Completion.PositiveTime,
      let y := openEndMap (d := d) e P
      1 / 2 < P.2.val →
      ∀ hp : y ∉ range (Completion.surfaceMap d),
        y ∈ T.target → q (T.symm y) < s ^ 2 →
        let c' := endBoundaryPoint G e P hp
        let w := tubeInverse k c'
        c' ∈ puncturedTube k ∧ ‖w.2‖ < s ∧ tubeMap k w = P.1 ∧
        T.symm y = ⟨endSurface d e (w.1, P.2), endNormalFrame d e (w.1, P.2) w.2⟩ ∧
        q (T.symm y) = ‖w.2‖ ^ 2) →
    let w := tubeInverse k ∘ c
    let p := fun u => ((w u).1, (Y u).2)
    ∀ᶠ u in 𝓝 z, c u ∈ puncturedTube k ∧ ‖(w u).2‖ < s ∧
      tubeMap k (w u) = (Y u).1 ∧
      endSurface d e (p u) = surfaceChart d a (ASDGeometry.baseCoordinates u) ∧
      (w u).2 = (endNormalFrame d e (p u)).symm
        (normalVector d a (endSurface d e (p u)) (ASDGeometry.normalProjection u)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro T s a e C z Y c hc hwin hchart hread
  let k := endKnot (K := K) e
  let w := tubeInverse k ∘ c
  filter_upwards [hc, hwin] with u hu hw
  obtain ⟨hs, ht, he, hp⟩ := hw
  obtain ⟨hmem, hsmall, hframe⟩ := hchart u hs
  rw [← he] at hmem hsmall hframe
  have hc' : endBoundaryPoint G e (Y u) hp = c u := Subtype.ext hu.symm
  have hr := hread (Y u) ht hp hmem hsmall
  rw [hc'] at hr
  obtain ⟨hm, hn, hmap, htotal, _⟩ := hr
  refine ⟨hm, hn, hmap, ?_⟩
  exact compareFrames d a (surfaceChart d a (ASDGeometry.baseCoordinates u)) e
    ((w u).1, (Y u).2) (w u).2 (ASDGeometry.normalProjection u) (htotal.symm.trans hframe)

-- Supply the actual functions for both metric computations. No
-- differentiability assumption on the change of normal frame is needed.
set_option maxHeartbeats 900000 in
theorem native_end_inverse_supplies_smooth_tube_germs :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let h := actualCompletedHeight d
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (r₀ s : ℝ), 0 < s → s ≤ r₀ →
    (∀ e : Bool, r₀ < tubeRadius (endKnot (K := K) e)) →
    (∀ y ∈ T.target, F (T.symm y) = y) →
    (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
      ‖v‖ < tubeRadius (endKnot (K := K) e) →
      F ⟨endSurface d e p, endNormalFrame d e p v⟩ = endDiskMap d e p v) →
    (∀ x : NormalTotal d, x.proj ∈ range (Completion.surfaceCore d) →
      q x ≤ s ^ 2 → h (F x) < 1 / 2) →
    ∀ (a : Completion.Surface d) (e : Bool) (C : AdaptedNormalChart G)
      (z : Model 4) (Y : Model 4 → UnitS3 × Completion.PositiveTime),
      z ∈ C.chart.source → ¬ (z 2 = 0 ∧ z 3 = 0) →
      MDifferentiableAt 𝓘(ℝ, Model 4) Completion.ambientEndModel Y z →
      1 / 2 < (Y z).2.val →
      openEndMap (d := d) e ∘ Y =ᶠ[𝓝 z] C.chart →
      (∀ u ∈ C.chart.source,
        let p := surfaceChart d a (ASDGeometry.baseCoordinates u)
        C.chart u ∈ T.target ∧ q (T.symm (C.chart u)) < s ^ 2 ∧
        T.symm (C.chart u) = ⟨p, normalVector d a p (ASDGeometry.normalProjection u)⟩) →
      let k := endKnot (K := K) e
      ∃ (p : Model 4 → Circle × Completion.PositiveTime) (f : Model 4 → Model 4),
        MDifferentiableAt 𝓘(ℝ, Model 4) Completion.surfaceEndModel p z ∧
        DifferentiableAt ℝ f z ∧
        Y =ᶠ[𝓝 z] (fun y => (tubeMap k ((p y).1, ASDGeometry.normalProjection (f y)), (p y).2)) ∧
        ‖ASDGeometry.normalProjection (f z)‖ < s ∧
        endSurface d e ∘ p =ᶠ[𝓝 z] surfaceChart d a ∘ ASDGeometry.baseCoordinates ∧
        ∀ᶠ y in 𝓝 z, ASDGeometry.normalProjection (f y) =
          (endNormalFrame d e (p y)).symm
            (normalVector d a (endSurface d e (p y)) (ASDGeometry.normalProjection y)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro F T r₀ s hs hsr hends hright hdisks hcore a e C z Y hz hn hY ht he hchart
  let k := endKnot (K := K) e
  have hwin := openEndWindow d e C z Y hz hn hY ht he
  have hp := hwin.self_of_nhds.2.2.2
  obtain ⟨c, _, hc, hdc⟩ :=
    spatialLift k z Y hY (endBoundaryPoint G e (Y z) hp) rfl
  have hg := coordinateGerm d T s a e C z Y c hc hwin hchart
    (high_tube_points_read_their_native_end_coordinates d F T r₀ s hs hsr
      hends hright hdisks hcore e)
  let w := tubeInverse k ∘ c
  let p := fun u => ((w u).1, (Y u).2)
  let f := fun u => ASDGeometry.normalInclusion (w u).2
  have hcenter := hg.self_of_nhds
  obtain ⟨hdp, hdf⟩ := inverseRegularity k z Y hY c hdc hcenter.1
  have hproj (u : Model 4) : ASDGeometry.normalProjection (f u) = (w u).2 :=
    projectIncluded _
  refine ⟨p, f, hdp, hdf, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hg] with u hu
    rw [hproj]
    exact Prod.ext hu.2.2.1.symm rfl
  · rw [hproj]
    exact hcenter.2.1
  · exact hg.mono fun _ hu => hu.2.2.2.1
  · filter_upwards [hg] with u hu
    exact (hproj u).trans hu.2.2.2.2

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let h := actualCompletedHeight d
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (r₀ s : ℝ), 0 < s → s ≤ r₀ →
    (∀ e : Bool, r₀ < tubeRadius (endKnot (K := K) e)) →
    (∀ y ∈ T.target, F (T.symm y) = y) →
    (∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
      ‖v‖ < tubeRadius (endKnot (K := K) e) →
      F ⟨endSurface d e p, endNormalFrame d e p v⟩ = endDiskMap d e p v) →
    (∀ x : NormalTotal d, x.proj ∈ range (Completion.surfaceCore d) →
      q x ≤ s ^ 2 → h (F x) < 1 / 2) →
    ∀ (a : Completion.Surface d) (e : Bool) (C : AdaptedNormalChart G)
      (z : Model 4) (Y : Model 4 → UnitS3 × Completion.PositiveTime),
      z ∈ C.chart.source → ¬ (z 2 = 0 ∧ z 3 = 0) →
      MDifferentiableAt 𝓘(ℝ, Model 4) Completion.ambientEndModel Y z →
      1 / 2 < (Y z).2.val →
      openEndMap (d := d) e ∘ Y =ᶠ[𝓝 z] C.chart →
      (∀ u ∈ C.chart.source,
        let p := surfaceChart d a (ASDGeometry.baseCoordinates u)
        C.chart u ∈ T.target ∧ q (T.symm (C.chart u)) < s ^ 2 ∧
        T.symm (C.chart u) = ⟨p, normalVector d a p (ASDGeometry.normalProjection u)⟩) →
      let k := endKnot (K := K) e
      ∃ (p : Model 4 → Circle × Completion.PositiveTime) (f : Model 4 → Model 4),
        MDifferentiableAt 𝓘(ℝ, Model 4) Completion.surfaceEndModel p z ∧
        DifferentiableAt ℝ f z ∧
        Y =ᶠ[𝓝 z] (fun y => (tubeMap k ((p y).1, ASDGeometry.normalProjection (f y)), (p y).2)) ∧
        ‖ASDGeometry.normalProjection (f z)‖ < s ∧
        endSurface d e ∘ p =ᶠ[𝓝 z] surfaceChart d a ∘ ASDGeometry.baseCoordinates ∧
        ∀ᶠ y in 𝓝 z, ASDGeometry.normalProjection (f y) =
          (endNormalFrame d e (p y)).symm
            (normalVector d a (endSurface d e (p y)) (ASDGeometry.normalProjection y)) := native_end_inverse_supplies_smooth_tube_germs

end KnotHolonomy.ProofExecution20261113.OriginalNativeEndInverseSuppliesSmoothTubeGerms
