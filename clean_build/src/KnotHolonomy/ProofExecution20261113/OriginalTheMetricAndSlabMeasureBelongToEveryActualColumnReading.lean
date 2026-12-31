import KnotHolonomy.ProofExecution20261113.OriginalEveryTranslatedRegularLiftHasOneFixedMeasureAndAnInvertibleFourRead

noncomputable section

open Set Filter Function MeasureTheory Bundle Manifold
open scoped _root_.Topology ContDiff Manifold EuclideanSpace ENNReal Classical
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndJointNativeDirections
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open scoped Matrix BigOperators Matrix.Norms.Elementwise
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint (SameFullPhysicalInput)

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 36000
set_option maxHeartbeats 88000000
set_option synthInstance.maxHeartbeats 1500000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

local notation "E4" => AffineSpace4
open OriginalEveryTranslatedRegularLiftHasOneFixedMeasureAndAnInvertibleFourRead

namespace KnotHolonomy.ProofExecution20261113.OriginalTheMetricAndSlabMeasureBelongToEveryActualColumnReading

universe u

private theorem transport_slab_restriction
    {P : Type*} {Y : Type*} [MeasurableSpace P] [MeasurableSpace Y]
    (μ : Measure P) (σ : Measure Y)
    (ξ ξ₀ : P → Y) (W U : Set P) (I : Set Y)
    (he : EqOn ξ ξ₀ U)
    (hm : MeasurableSet (W ∩ (U ∩ ξ₀ ⁻¹' I)))
    (hinj : InjOn ξ₀ (W ∩ (U ∩ ξ₀ ⁻¹' I)))
    (hmap : Measure.map ξ₀ (μ.restrict (W ∩ (U ∩ ξ₀ ⁻¹' I))) =
      σ.restrict (ξ₀ '' (W ∩ (U ∩ ξ₀ ⁻¹' I)))) :
    let W' := W ∩ (U ∩ ξ ⁻¹' I)
    MeasurableSet W' ∧ InjOn ξ W' ∧
    Measure.map ξ (μ.restrict W') = σ.restrict (ξ '' W') := by
  intro W'
  have hw : W' = W ∩ (U ∩ ξ₀ ⁻¹' I) :=
    congrArg (fun Z => W ∩ Z) (he.inter_preimage_eq I)
  have hm' : MeasurableSet W' := by
    rw [hw]
    exact hm
  have he' : EqOn ξ ξ₀ W' := fun _ hp => he hp.2.1
  refine ⟨hm', ?_, ?_⟩
  · refine InjOn.congr ?_ he'.symm
    rw [hw]
    exact hinj
  · calc
      Measure.map ξ (μ.restrict W') =
          Measure.map ξ₀ (μ.restrict W') :=
        Measure.map_congr (he'.aeEq_restrict hm')
      _ = σ.restrict (ξ '' W') := by
        rw [he'.image_eq, hw]
        exact hmap

private theorem columns_determine_right_product
    (J : E4 ≃L[ℝ] (ℝ × Model 3)) (E : Fin 4 → ℝ × Model 3)
    (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    let R := Matrix.of (fun i k => (J.symm (E k)) i)
    (R * M) i j =
      (EuclideanSpace.proj i : E4 →L[ℝ] ℝ) (∑ k, M k j • J.symm (E k)) := by
  intro R
  rw [Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [map_smul, smul_eq_mul]
  exact mul_comm _ _

private theorem same_matrix_of_same_read
    (D : E4 →L[ℝ] (ℝ × Model 3)) (E : Fin 4 → ℝ × Model 3)
    (M M' : Matrix (Fin 4) (Fin 4) ℝ)
    (hD : D.IsInvertible)
    (hr : Matrix.of (fun i k => (D.inverse (E k)) i) * M = 1)
    (hcols : ∀ J : E4 ≃L[ℝ] (ℝ × Model 3), ∀ i,
      (∑ k, M' k i • J.symm (E k)) = ∑ k, M k i • J.symm (E k)) :
    M' = M := by
  obtain ⟨J, hJ⟩ := hD
  rw [← hJ, ContinuousLinearMap.inverse_equiv] at hr
  let R := Matrix.of (fun i k => (J.symm (E k)) i)
  have hr' : R * M' = 1 := by
    have he : R * M' = R * M := by
      ext i j
      exact (columns_determine_right_product J E M' i j).trans
        ((congrArg (EuclideanSpace.proj i : E4 →L[ℝ] ℝ) (hcols J j)).trans
          (columns_determine_right_product J E M i j).symm)
    exact he.trans hr
  have hr₀ : R * M = 1 := hr
  exact (Matrix.inv_eq_right_inv hr').symm.trans (Matrix.inv_eq_right_inv hr₀)

private theorem same_read_on_open_set
    (χ χ₀ : E4 → ℝ × Model 3) (V : Set E4)
    (hV : IsOpen V) (he : EqOn χ χ₀ V)
    (z : E4) (hz : z ∈ V) (J : E4 ≃L[ℝ] (ℝ × Model 3)) :
    fderiv ℝ (J.symm ∘ χ) z = fderiv ℝ (J.symm ∘ χ₀) z := by
  have hnear :
      (J.symm ∘ χ) =ᶠ[𝓝 z] (J.symm ∘ χ₀) := by
    filter_upwards [hV.mem_nhds hz] with y hy
    exact congrArg J.symm (he hy)
  exact hnear.fderiv_eq (𝕜 := ℝ)

private theorem derivative_of_same_read
    (χ χ₀ : E4 → ℝ × Model 3) (V : Set E4)
    (hV : IsOpen V) (he : EqOn χ χ₀ V)
    (z : E4) (hz : z ∈ V)
    (hs : ContDiffAt ℝ 1 χ₀ z) (hD : (fderiv ℝ χ₀ z).IsInvertible) :
    ∃ D' : E4 ≃L[ℝ] (ℝ × Model 3), HasFDerivAt χ (D' : E4 →L[ℝ] (ℝ × Model 3)) z := by
  obtain ⟨D', hd⟩ := hD
  refine ⟨D', ?_⟩
  rw [hd]
  apply (hs.differentiableAt one_ne_zero).hasFDerivAt.congr_of_eventuallyEq
  filter_upwards [hV.mem_nhds hz] with y hy
  exact he hy

theorem the_metric_and_slab_measure_belong_to_every_actual_column_reading :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    ∀ hG : S.GeometryConditions, 0 < (ν : ℝ) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
      let j := fun x : NativeEndCylinder K e => (c x).val
      let dEnd := endTimeProduct K e
      let U := nativeEndRegion S.completion e
      ∀ θ : NativeP S → ℝ × EndBase K e,
        Measurable θ → (∀ x, θ (j x) = dEnd x) →
        IsOpen U ∧ ContinuousOn θ U ∧
        ∀ (i : (NativeP S) ⊕ Completion.Surface disk) (R : ℝ),
        let charts := fun s => S.atlas.charts s
        let X := fun a : (NativeP S) => extChartAt (𝓡 4) a
        let ctr := fun j : (NativeP S) ⊕ Completion.Surface disk => Sum.elim
          (fun a : (NativeP S) => X a a)
          (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
        let c₀ := ctr i
        let Ω := Metric.ball c₀ R
        let W : Set (NativeP S) := Sum.elim
          (fun a : (NativeP S) => (X a).source ∩ ((X a) ⁻¹' Ω))
          (fun s => {p : (NativeP S) | p.val ∈ (charts s).chart.chart.target ∧
            dist ((charts s).chart.chart.symm p.val) c₀ < R}) i
        let D := Sum.elim (fun a : (NativeP S) => (X a).target)
          (fun s => ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart) i
        let ρ := Sum.elim (fun a : (NativeP S) =>
          AdjointCoordinateDensity.density S.completion S.metricData.metric a)
          (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s)) i
        (∀ s, i = .inr s → ASDGeometry.normalProjection c₀ = 0) →
        0 < R →
        ContinuousOn ρ (Metric.closedBall c₀ (R / 2)) →
        (∀ x ∈ Metric.closedBall c₀ (R / 2), 0 < ρ x) →
        MeasurableSet W →
        let Y := EndBase K e
        let F := ℝ × Model 3
        let B := Y × ↥Completion.PositiveTime
        let σ := fun y : Y =>
          stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
        let jEnd := actualEndMap S.completion e
        let E : Fin 4 → Y → F :=
          Fin.cons (fun _ => (1, 0)) (fun k y =>
            (0, mfderiv (𝓡 3) (𝓡 3) σ y
              (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
        let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
        ∀ (x : ℕ → S.Configuration) (Fraw : ℕ → ASDClosedGraph.TwoForm S.bundle)
          (sgn : ℝ) (g : E4 → Matrix (Fin 4) (Fin 4) ℝ)
          (A : ℕ → Fin 4 → E4 → ASDAdjoint.AdjointModel)
          (D₀ : ℕ → Fin 4 → Fin 4 → E4 → ASDAdjoint.AdjointModel),
        SameFullPhysicalInput S x Fraw hG i R sgn g A D₀ →
        ∀ (L Pscale : E4 ≃L[ℝ] E4) (t : ℝ),
          0 < t → t < 1 → (∀ z, Pscale z = t • L z) →
          let α := actualAffineCoordinateEquiv c₀ Pscale
          let P₀ := Matrix.of (fun i j : Fin 4 => (L (eᵢ j)) i)
          let G := fun z => P₀ᵀ * (g (α z) * P₀)
          ∀ T : Set E4, IsOpen T → 0 ∈ T → G 0 = 1 →
          ContDiffOn ℝ ∞ G T → (∀ z ∈ T, (G z).PosDef) →
          let η := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (ρ x))
          ∀ q₀ q : E4 → NativeP S,
            (Sum.elim (fun a : (NativeP S) => q₀ = (X a).symm)
            (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart,
              q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) i) →
            Set.EqOn q q₀ D → Measurable q → η.map q = S.measure.restrict W →
            ∃ C : ℝ≥0∞, C ≠ (⊤ : ℝ≥0∞) ∧ ∃ r : ℝ, 0 < r ∧
            Metric.closedBall 0 r ⊆ T ∧
            α '' Metric.closedBall 0 r ⊆ Metric.ball c₀ (R / 2) ∧
            ∀ (s a b : ℝ) (V : Set E4),
              let τ := fun p : ℝ × EndBase K e => (p.1 + s, p.2)
              let ξ := τ ∘ θ
              let slabMeasure := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
              let W' := W ∩ (U ∩ ξ ⁻¹' (Icc a b ×ˢ univ))
              let Q := q ∘ α
              let endRead := ξ ∘ Q
              ∀ (hs : 0 ≤ s) (f : NativeP S → NativeP S),
              ContMDiffOn (𝓡 4) (𝓡 4) ∞ f U →
              (∀ (p : B) (hp : 1 < p.2.val),
                f (jEnd p) = jEnd (p.1, ⟨p.2.val + s, by
                  change 0 < p.2.val + s
                  exact add_pos_of_pos_of_nonneg (lt_trans zero_lt_one hp) hs⟩)) →
              IsOpen V → V ⊆ Metric.ball 0 r → α '' V ⊆ D →
              MapsTo Q V U → (∀ x ∈ V, (endRead x).1 ∈ Ioo a b) →
              MapsTo Q V W ∧ ContinuousOn Q V ∧
              MeasurableSet W' ∧ W' ⊆ W ∧ Measurable ξ ∧ InjOn ξ W' ∧
              MapsTo Q V W' ∧ Measurable endRead ∧ ContinuousOn endRead V ∧
              MapsTo endRead V (Ioo a b ×ˢ univ) ∧
              Measure.map endRead (volume.restrict V) ≤ C • slabMeasure ∧
              Measure.map ξ (S.measure.restrict W') = slabMeasure.restrict (ξ '' W') ∧
              let χπ := fun z => ((endRead z).1, σ (endRead z).2)
              ContDiffOn ℝ ∞ χπ V ∧
              (∀ x ∈ V, ∀ y ∈ V, χπ x = χπ y ↔ Q x = Q y) ∧
              (∀ z ∈ V, ∃ D' : E4 ≃L[ℝ] F, HasFDerivAt χπ (D' : E4 →L[ℝ] F) z) ∧
              ∀ M' : E4 → Matrix (Fin 4) (Fin 4) ℝ,
                (∀ z ∈ V, ∀ J : E4 ≃L[ℝ] F,
                  let χ := J.symm ∘ χπ
                  ∀ i, fderiv ℝ χ z (eᵢ i) =
                    ∑ k, M' z k i • J.symm (E k (endRead z).2)) →
                ∀ z ∈ V, (M' z)ᵀ * M' z = t ^ 2 • G z := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hG hν e c hc j dEnd U θ hm hθ
  obtain ⟨θ₀, _, hθ₀, hU, hcont, hcharts⟩ :=
    every_translated_regular_lift_has_one_fixed_measure_and_an_invertible_four_read S hG hν e c hc
  have hsame : EqOn θ θ₀ U := by
    intro p hp
    obtain ⟨y, hy⟩ := c.surjective ⟨p, hp⟩
    have hj : j y = p := congrArg Subtype.val hy
    rw [← hj, hθ y, hθ₀ y]
  refine ⟨hU, hcont.congr hsame, ?_⟩
  intro i R charts X ctr c₀ Ω W D ρ haxis hR hρ hpos hW
    Y F B σ jEnd E eᵢ x Fraw sgn g A D₀ hraw
    L Pscale t ht ht₁ hscale α P₀ G T hT hzero hId hsmooth hpd
    η q₀ q hread heq hq hqmap
  obtain ⟨C, hC, r, hr, hrT, hrα, hslabs⟩ :=
    hcharts i R haxis hR hρ hpos hW x Fraw sgn g A D₀ hraw
      L Pscale t ht ht₁ hscale T hT hzero hId hsmooth hpd q₀ q hread heq hq hqmap
  refine ⟨C, hC, r, hr, hrT, hrα, ?_⟩
  intro s a b V τ ξ slabMeasure W' Q endRead hs f hf hshift hV hVr hD hQU htime
  let ξ₀ := τ ∘ θ₀
  let end₀ := ξ₀ ∘ Q
  let W₀ := W ∩ (U ∩ ξ₀ ⁻¹' (Icc a b ×ˢ univ))
  have hξ : EqOn ξ ξ₀ U := fun _ hp => congrArg τ (hsame hp)
  have hreadEq : EqOn endRead end₀ V := fun _ hz => hξ (hQU hz)
  have htime₀ : ∀ z ∈ V, (end₀ z).1 ∈ Ioo a b := by
    intro z hz
    rw [← hreadEq hz]
    exact htime z hz
  obtain ⟨hbase, hchart⟩ :=
    hslabs s a b V hs f hf hshift hV hVr hD hQU htime₀
  obtain ⟨hQW, hcQ, hw₀, hsub, _, hinj, hQW₀, _, hc₀, hmap, hbound, hrestrict, _⟩ := hbase
  have hw : W' = W₀ :=
    congrArg (fun Z => W ∩ Z) (hξ.inter_preimage_eq (Icc a b ×ˢ univ))
  obtain ⟨hw', hinj', hrestrict'⟩ :=
    transport_slab_restriction S.measure slabMeasure ξ ξ₀ W U (Icc a b ×ˢ univ)
      hξ hw₀ hinj hrestrict
  have hτ : Measurable τ :=
    (measurable_fst.add measurable_const).prodMk measurable_snd
  have hmξ : Measurable ξ := hτ.comp hm
  have hmend : Measurable endRead := hmξ.comp (hq.comp α.continuous.measurable)
  have hsub' : W' ⊆ W := by
    rw [hw]
    exact hsub
  have hQW' : MapsTo Q V W' := by
    rw [hw]
    exact hQW₀
  have hcend : ContinuousOn endRead V :=
    ContinuousOn.congr hc₀ hreadEq
  have hmaps : MapsTo endRead V (Ioo a b ×ˢ univ) :=
    MapsTo.congr hmap hreadEq.symm
  refine ⟨hQW, hcQ, hw', hsub', hmξ, hinj', hQW', hmend, hcend, hmaps,
    ?_, hrestrict', ?_⟩
  · have hae : endRead =ᵐ[volume.restrict V] end₀ :=
      hreadEq.aeEq_restrict hV.measurableSet
    calc
      Measure.map endRead (volume.restrict V) =
          Measure.map end₀ (volume.restrict V) :=
        Measure.map_congr hae
      _ ≤ C • slabMeasure := hbound
  intro χπ
  let χ₀ := fun z => ((end₀ z).1, σ (end₀ z).2)
  have hχ : EqOn χπ χ₀ V := by
    intro z hz
    exact congrArg (fun y : ℝ × Y => (y.1, σ y.2)) (hreadEq hz)
  obtain ⟨M, _, hs₀, hfib, _, hpoint⟩ := hchart
  refine ⟨ContDiffOn.congr hs₀ hχ, ?_, ?_, ?_⟩
  · intro z hz y hy
    rw [hχ hz, hχ hy]
    exact hfib z hz y hy
  · intro z hz
    obtain ⟨_, hinv, _, _, _, _, _, _, _, hdiff, _⟩ := hpoint z hz
    exact derivative_of_same_read χπ χ₀ V hV hχ z hz hdiff hinv
  · intro M' hM' z hz
    obtain ⟨_, hinv, _, _, hgram, _, _, _, hactual, _, hJ, _⟩ := hpoint z hz
    have hcol : M' z = M z := by
      apply same_matrix_of_same_read (fderiv ℝ χ₀ z)
        (fun k => E k (end₀ z).2) (M z) (M' z) hinv hactual.2.1
      intro J i
      have hnew : fderiv ℝ (J.symm ∘ χπ) z (eᵢ i) =
          ∑ k, M' z k i • J.symm (E k (endRead z).2) := hM' z hz J i
      rw [same_read_on_open_set χπ χ₀ V hV hχ z hz J, hreadEq hz] at hnew
      exact hnew.symm.trans ((hJ J).2.2.2 i)
    rw [hcol]
    exact hgram

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    ∀ hG : S.GeometryConditions, 0 < (ν : ℝ) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
      let j := fun x : NativeEndCylinder K e => (c x).val
      let dEnd := endTimeProduct K e
      let U := nativeEndRegion S.completion e
      ∀ θ : NativeP S → ℝ × EndBase K e,
        Measurable θ → (∀ x, θ (j x) = dEnd x) →
        IsOpen U ∧ ContinuousOn θ U ∧
        ∀ (i : (NativeP S) ⊕ Completion.Surface disk) (R : ℝ),
        let charts := fun s => S.atlas.charts s
        let X := fun a : (NativeP S) => extChartAt (𝓡 4) a
        let ctr := fun j : (NativeP S) ⊕ Completion.Surface disk => Sum.elim
          (fun a : (NativeP S) => X a a)
          (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
        let c₀ := ctr i
        let Ω := Metric.ball c₀ R
        let W : Set (NativeP S) := Sum.elim
          (fun a : (NativeP S) => (X a).source ∩ ((X a) ⁻¹' Ω))
          (fun s => {p : (NativeP S) | p.val ∈ (charts s).chart.chart.target ∧
            dist ((charts s).chart.chart.symm p.val) c₀ < R}) i
        let D := Sum.elim (fun a : (NativeP S) => (X a).target)
          (fun s => ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart) i
        let ρ := Sum.elim (fun a : (NativeP S) =>
          AdjointCoordinateDensity.density S.completion S.metricData.metric a)
          (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s)) i
        (∀ s, i = .inr s → ASDGeometry.normalProjection c₀ = 0) →
        0 < R →
        ContinuousOn ρ (Metric.closedBall c₀ (R / 2)) →
        (∀ x ∈ Metric.closedBall c₀ (R / 2), 0 < ρ x) →
        MeasurableSet W →
        let Y := EndBase K e
        let F := ℝ × Model 3
        let B := Y × ↥Completion.PositiveTime
        let σ := fun y : Y =>
          stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
        let jEnd := actualEndMap S.completion e
        let E : Fin 4 → Y → F :=
          Fin.cons (fun _ => (1, 0)) (fun k y =>
            (0, mfderiv (𝓡 3) (𝓡 3) σ y
              (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
        let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
        ∀ (x : ℕ → S.Configuration) (Fraw : ℕ → ASDClosedGraph.TwoForm S.bundle)
          (sgn : ℝ) (g : E4 → Matrix (Fin 4) (Fin 4) ℝ)
          (A : ℕ → Fin 4 → E4 → ASDAdjoint.AdjointModel)
          (D₀ : ℕ → Fin 4 → Fin 4 → E4 → ASDAdjoint.AdjointModel),
        SameFullPhysicalInput S x Fraw hG i R sgn g A D₀ →
        ∀ (L Pscale : E4 ≃L[ℝ] E4) (t : ℝ),
          0 < t → t < 1 → (∀ z, Pscale z = t • L z) →
          let α := actualAffineCoordinateEquiv c₀ Pscale
          let P₀ := Matrix.of (fun i j : Fin 4 => (L (eᵢ j)) i)
          let G := fun z => P₀ᵀ * (g (α z) * P₀)
          ∀ T : Set E4, IsOpen T → 0 ∈ T → G 0 = 1 →
          ContDiffOn ℝ ∞ G T → (∀ z ∈ T, (G z).PosDef) →
          let η := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (ρ x))
          ∀ q₀ q : E4 → NativeP S,
            (Sum.elim (fun a : (NativeP S) => q₀ = (X a).symm)
            (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart,
              q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) i) →
            Set.EqOn q q₀ D → Measurable q → η.map q = S.measure.restrict W →
            ∃ C : ℝ≥0∞, C ≠ (⊤ : ℝ≥0∞) ∧ ∃ r : ℝ, 0 < r ∧
            Metric.closedBall 0 r ⊆ T ∧
            α '' Metric.closedBall 0 r ⊆ Metric.ball c₀ (R / 2) ∧
            ∀ (s a b : ℝ) (V : Set E4),
              let τ := fun p : ℝ × EndBase K e => (p.1 + s, p.2)
              let ξ := τ ∘ θ
              let slabMeasure := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
              let W' := W ∩ (U ∩ ξ ⁻¹' (Icc a b ×ˢ univ))
              let Q := q ∘ α
              let endRead := ξ ∘ Q
              ∀ (hs : 0 ≤ s) (f : NativeP S → NativeP S),
              ContMDiffOn (𝓡 4) (𝓡 4) ∞ f U →
              (∀ (p : B) (hp : 1 < p.2.val),
                f (jEnd p) = jEnd (p.1, ⟨p.2.val + s, by
                  change 0 < p.2.val + s
                  exact add_pos_of_pos_of_nonneg (lt_trans zero_lt_one hp) hs⟩)) →
              IsOpen V → V ⊆ Metric.ball 0 r → α '' V ⊆ D →
              MapsTo Q V U → (∀ x ∈ V, (endRead x).1 ∈ Ioo a b) →
              MapsTo Q V W ∧ ContinuousOn Q V ∧
              MeasurableSet W' ∧ W' ⊆ W ∧ Measurable ξ ∧ InjOn ξ W' ∧
              MapsTo Q V W' ∧ Measurable endRead ∧ ContinuousOn endRead V ∧
              MapsTo endRead V (Ioo a b ×ˢ univ) ∧
              Measure.map endRead (volume.restrict V) ≤ C • slabMeasure ∧
              Measure.map ξ (S.measure.restrict W') = slabMeasure.restrict (ξ '' W') ∧
              let χπ := fun z => ((endRead z).1, σ (endRead z).2)
              ContDiffOn ℝ ∞ χπ V ∧
              (∀ x ∈ V, ∀ y ∈ V, χπ x = χπ y ↔ Q x = Q y) ∧
              (∀ z ∈ V, ∃ D' : E4 ≃L[ℝ] F, HasFDerivAt χπ (D' : E4 →L[ℝ] F) z) ∧
              ∀ M' : E4 → Matrix (Fin 4) (Fin 4) ℝ,
                (∀ z ∈ V, ∀ J : E4 ≃L[ℝ] F,
                  let χ := J.symm ∘ χπ
                  ∀ i, fderiv ℝ χ z (eᵢ i) =
                    ∑ k, M' z k i • J.symm (E k (endRead z).2)) →
                ∀ z ∈ V, (M' z)ᵀ * M' z = t ^ 2 • G z := the_metric_and_slab_measure_belong_to_every_actual_column_reading.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheMetricAndSlabMeasureBelongToEveryActualColumnReading
