import KnotHolonomy.ProofExecution20261113.OriginalTheTranslatedSlabsShareOneActualDensityAndOneInverseMetric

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
set_option maxRecDepth 96000
set_option maxHeartbeats 240000000
set_option synthInstance.maxHeartbeats 4500000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

local notation "E4" => AffineSpace4
open KnotHolonomy.Analysis.SU2AngularConnection
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck)
open OriginalTheTranslatedSlabsShareOneActualDensityAndOneInverseMetric

namespace KnotHolonomy.ProofExecution20261113.OriginalOneColumnReadingRecoversTheWholeMetricOnEverySampleWindow

universe u

theorem one_column_reading_recovers_the_whole_metric_on_every_sample_window :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (NativeP S) := borel _
    ∀ hG : S.GeometryConditions, 1 < ν →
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
        let tr := fun a : NativeP S => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
        let ctr := fun j : (NativeP S) ⊕ Completion.Surface disk => Sum.elim
          (fun a : (NativeP S) => X a a)
          (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
        let valid := fun j : NativeP S ⊕ Completion.Surface disk => Sum.elim
          (fun a : NativeP S => (X a).target ∩ ((X a).symm ⁻¹' (tr a).baseSet))
          (fun s => ASDGeometry.uniformizingSource S.completion ν (charts s).chart) j
        let c₀ := ctr i
        let Ω := Metric.ball c₀ R
        let W : Set (NativeP S) := Sum.elim
          (fun a : (NativeP S) => (X a).source ∩ ((X a) ⁻¹' Ω))
          (fun s => {p : (NativeP S) | p.val ∈ (charts s).chart.chart.target ∧
            dist ((charts s).chart.chart.symm p.val) c₀ < R}) i
        let D := Sum.elim (fun a : (NativeP S) => (X a).target)
          (fun s => ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart) i
        let d := Sum.elim (fun a : (NativeP S) =>
          AdjointCoordinateDensity.density S.completion S.metricData.metric a)
          (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s)) i
        let ord := fun j : NativeP S ⊕ Completion.Surface disk => Sum.elim (fun _ => 1) (fun _ => ν) j
        (∀ s, i = .inr s → ASDGeometry.normalProjection c₀ = 0) →
        0 < R →
        Metric.closedBall c₀ R ⊆ valid i →
        let Y := EndBase K e
        let F := ℝ × Model 3
        let σ := fun y : Y =>
          stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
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
        ∀ (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4) (Pscale : E4 ≃L[ℝ] E4),
          0 < t → t < 1 → (∀ z, Pscale z = t • L z) →
          α = actualAffineCoordinateEquiv c₀ Pscale →
        (∀ z, α z = L (L.symm c₀ + t • z)) →
        (∀ k z, α (integerDeck (ord i) k z) = c₀ + integerDeck (ord i) k (α z - c₀)) →
          let P₀ := Matrix.of (fun i j : Fin 4 => (L (eᵢ j)) i)
          let G := fun z => P₀ᵀ * (g (α z) * P₀)
          ∀ T : Set E4, IsOpen T → 0 ∈ T → G 0 = 1 →
          ContDiffOn ℝ ∞ G T → (∀ z ∈ T, (G z).PosDef) →
          α '' T ⊆ Ω →
          let η := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (d x))
          ∀ q₀ q : E4 → NativeP S,
            (Sum.elim (fun a : (NativeP S) => q₀ = (X a).symm)
            (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart,
              q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) i) →
            Set.EqOn q q₀ D → Measurable q → η.map q = S.measure.restrict W →
        AEMeasurable d (volume.restrict Ω) ∧
        (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, 0 ≤ d y) ∧
        ContinuousOn d (Metric.closedBall c₀ (R / 2)) ∧
        (∀ y ∈ Metric.closedBall c₀ (R / 2), 0 < d y) ∧
        MeasurableSet W ∧ (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, y ∈ D) ∧
          ∃ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
              (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (hfin : Fintype Γ),
            letI : Fintype Γ := hfin
            let O := fun γ : Γ => γ.val.1.toHomeomorph
            (∀ δ γ : Γ, ∀ y : Model 4, O δ (O γ y) = O (δ * γ) y) ∧
            (∀ δ, MeasurePreserving (O δ) volume volume) ∧
            (∀ δ, O δ '' Ω = Ω) ∧
            (∀ δ, MapsTo (O δ) D D) ∧
            (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) ∧
            let D₁ := fun z : Model 4 => ∑ δ : Γ, d ((O δ).symm (α z))
            let ρ := fun z => D₁ z / D₁ 0
            (∀ δ, ContDiffOn ℝ ∞ (fun z => d ((O δ).symm (α z))) T) ∧
            0 < D₁ 0 ∧ ρ 0 = 1 ∧ ContDiffOn ℝ ∞ ρ T ∧ (∀ z ∈ T, 0 < ρ z) ∧
            ∃ C : ℝ≥0∞, C ≠ (⊤ : ℝ≥0∞) ∧ ∃ r : ℝ, 0 < r ∧
            Metric.closedBall 0 r ⊆ T ∧
            α '' Metric.closedBall 0 r ⊆ Metric.ball c₀ (R / 2) ∧
            ∀ U₀ V W₁ : Set E4,
              IsOpen U₀ → IsOpen V → IsOpen W₁ →
              U₀ ⊆ T → W₁ ⊆ Metric.ball 0 r → V ⊆ W₁ → W₁ ⊆ U₀ →
              volume.restrict V = volume.restrict U₀ →
              α '' W₁ ⊆ D →
              let Q := q ∘ α
              MapsTo Q W₁ U →
              (∀ z ∈ W₁, actualCompletedHeight disk (Q z).val ∈ Ioo (5 / 2) (129 / 32)) →
              ∀ t₀ : ℕ → ℕ, (∀ n, 3 ≤ t₀ n) →
              let a := fun n => (t₀ n : ℝ) - 1
              let b := fun n => (t₀ n : ℝ) + 2
              let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
              let π₀ := fun (n : ℕ) (z : E4) => ((θ (Q z)).1 + s n, (θ (Q z)).2)
              let χ := fun (n : ℕ) (z : E4) => ((π₀ n z).1, σ (π₀ n z).2)
              ∀ f : ℕ → NativeP S → NativeP S,
              (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) U) →
              (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
                ∀ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
                  (f n (ASDGeometry.endPoint S.completion e z hz)).val =
                    ASDGeometry.openEndMap (d := disk) e
                      (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z)) →
              ∀ M' : E4 → Matrix (Fin 4) (Fin 4) ℝ,
              (∀ n, ∀ z ∈ W₁, ∀ J : E4 ≃L[ℝ] F,
                let ψ := J.symm ∘ χ n
                ∀ i, fderiv ℝ ψ z (eᵢ i) =
                  ∑ k, M' z k i • J.symm (E k (π₀ n z).2)) →
              ∀ n,
              let τ := fun p : ℝ × EndBase K e => (p.1 + s n, p.2)
              let ξ := τ ∘ θ
              let slabMeasure := ((volume : Measure ℝ).restrict (Icc (a n) (b n))).prod (endBaseVolume K ν e)
              let W' := W ∩ (U ∩ ξ ⁻¹' (Icc (a n) (b n) ×ˢ univ))
              let endRead := ξ ∘ Q
              MapsTo Q W₁ W ∧ ContinuousOn Q W₁ ∧
              MeasurableSet W' ∧ W' ⊆ W ∧ Measurable ξ ∧ InjOn ξ W' ∧
              MapsTo Q W₁ W' ∧ Measurable endRead ∧ ContinuousOn endRead W₁ ∧
              MapsTo endRead W₁ (Ioo (a n) (b n) ×ˢ univ) ∧
              Measure.map endRead (volume.restrict W₁) ≤ C • slabMeasure ∧
              Measure.map ξ (S.measure.restrict W') = slabMeasure.restrict (ξ '' W') ∧
              let χπ := fun z => ((endRead z).1, σ (endRead z).2)
              ContDiffOn ℝ ∞ χπ W₁ ∧
              (∀ x ∈ W₁, ∀ y ∈ W₁, χπ x = χπ y ↔ Q x = Q y) ∧
              (∀ z ∈ W₁, ∃ D' : E4 ≃L[ℝ] F, HasFDerivAt χπ (D' : E4 →L[ℝ] F) z) ∧
              (∀ z ∈ W₁, (M' z)ᵀ * M' z = t ^ 2 • G z) ∧
            let κ := fun (δ : Γ) (z : Model 4) => α.symm (O δ (α z))
            (∀ δ, ContinuousOn (fun z => d ((O δ).symm (α z))) W₁) ∧
            (∀ δ, ContDiff ℝ 1 (κ δ)) ∧
            (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) ∧
            (∀ x ∈ W₁, ∀ y ∈ W₁, χπ x = χπ y ↔ ∃ δ, κ δ x = y) ∧
              α '' V ⊆ D ∧ MapsTo Q V W' ∧
              MapsTo endRead V (Ioo (a n) (b n) ×ˢ univ) ∧
              Measure.map endRead (volume.restrict V) ≤ C • slabMeasure ∧
              (∀ᵐ z ∂(volume : Measure E4).restrict U₀,
                0 < ρ z ∧ z ∈ V ∧ α z ∈ D ∧ Q z ∈ W') := by
  classical
  intro K disk ν omega S
  letI := S.completion.ambientT2
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (NativeP S) := borel _
  intro hG hν e c hc j dEnd U θ hm hθ
  obtain ⟨hU, hθcont, hcharts⟩ :=
    the_translated_slabs_share_one_actual_density_and_one_inverse_metric
      S hG hν e c hc θ hm hθ
  refine ⟨hU, hθcont, ?_⟩
  intro i R charts X tr ctr valid c₀ Ω W D d ord haxis hR hvalid
    Y F σ E eᵢ x Fraw sgn g A D₀ hraw
    L t α Pscale ht ht₁ hscale hα ha hd
    P₀ G T hT hzero hId hsmooth hpd hαT
    η q₀ q hread heq hq hqmap
  subst α
  obtain ⟨hdmeas, hdnn, hdcont, hdpos, hW, hDae,
      Γ, hfin, hmul, hpres, hball, hstable, horbit,
      hterm, hden, hone, hρsmooth, hρpos,
      C, hC, r, hr, hrT, hrα, hslabs⟩ :=
    hcharts i R haxis hR hvalid x Fraw sgn g A D₀ hraw
      L Pscale t ht ht₁ hscale ha hd
      T hT hzero hId hsmooth hpd hαT q₀ q hread heq hq hqmap
  letI : Fintype Γ := hfin
  refine ⟨hdmeas, hdnn, hdcont, hdpos, hW, hDae,
    Γ, hfin, hmul, hpres, hball, hstable, horbit,
    hterm, hden, hone, hρsmooth, hρpos,
    C, hC, r, hr, hrT, hrα, ?_⟩
  intro U₀ V W₁ _hU₀ hV hW₁ hU₀T hsmall hVW hWU hvol
    hD Q hQU hmid t₀ ht₀ a b s π₀ χ f hf hshift M' hcol
    n τ ξ slabMeasure W' endRead

  -- Specialize the common column reading on the entire open window.
  obtain ⟨hQW, hQcont, hW'meas, hW'sub, hξmeas, hξinj,
      hQW', hπmeas, hπcont, hπtarget, hπbound, hξmap,
      hχsmooth, hχfiber, hχderiv, hmetric,
      hcontinuous, hdiff, hproduct, hfibers⟩ :=
    hslabs (t₀ n) (ht₀ n) (f n) (hf n) (hshift n)
      W₁ hW₁ hsmall hD hQU hmid
  have hgram := hmetric M' (hcol n)
  refine ⟨hQW, hQcont, hW'meas, hW'sub, hξmeas, hξinj,
    hQW', hπmeas, hπcont, hπtarget, hπbound, hξmap,
    hχsmooth, hχfiber, hχderiv, hgram,
    hcontinuous, hdiff, hproduct, hfibers, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hD ⟨z, hVW hz, rfl⟩
  · intro z hz
    exact hQW' (hVW hz)
  · intro z hz
    exact hπtarget (hVW hz)
  · exact (Measure.map_mono (Measure.restrict_mono_set _ hVW) hπmeas).trans hπbound
  · have hsample : ∀ᵐ z ∂(volume : Measure E4).restrict U₀, z ∈ V := by
      rw [← hvol]
      exact ae_restrict_mem hV.measurableSet
    filter_upwards [hsample] with z hz
    have hzW := hVW hz
    exact ⟨hρpos z (hU₀T (hWU hzW)), hz, hD ⟨z, hzW, rfl⟩, hQW' hzW⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (NativeP S) := borel _
    ∀ hG : S.GeometryConditions, 1 < ν →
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
        let tr := fun a : NativeP S => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
        let ctr := fun j : (NativeP S) ⊕ Completion.Surface disk => Sum.elim
          (fun a : (NativeP S) => X a a)
          (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
        let valid := fun j : NativeP S ⊕ Completion.Surface disk => Sum.elim
          (fun a : NativeP S => (X a).target ∩ ((X a).symm ⁻¹' (tr a).baseSet))
          (fun s => ASDGeometry.uniformizingSource S.completion ν (charts s).chart) j
        let c₀ := ctr i
        let Ω := Metric.ball c₀ R
        let W : Set (NativeP S) := Sum.elim
          (fun a : (NativeP S) => (X a).source ∩ ((X a) ⁻¹' Ω))
          (fun s => {p : (NativeP S) | p.val ∈ (charts s).chart.chart.target ∧
            dist ((charts s).chart.chart.symm p.val) c₀ < R}) i
        let D := Sum.elim (fun a : (NativeP S) => (X a).target)
          (fun s => ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart) i
        let d := Sum.elim (fun a : (NativeP S) =>
          AdjointCoordinateDensity.density S.completion S.metricData.metric a)
          (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s)) i
        let ord := fun j : NativeP S ⊕ Completion.Surface disk => Sum.elim (fun _ => 1) (fun _ => ν) j
        (∀ s, i = .inr s → ASDGeometry.normalProjection c₀ = 0) →
        0 < R →
        Metric.closedBall c₀ R ⊆ valid i →
        let Y := EndBase K e
        let F := ℝ × Model 3
        let σ := fun y : Y =>
          stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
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
        ∀ (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4) (Pscale : E4 ≃L[ℝ] E4),
          0 < t → t < 1 → (∀ z, Pscale z = t • L z) →
          α = actualAffineCoordinateEquiv c₀ Pscale →
        (∀ z, α z = L (L.symm c₀ + t • z)) →
        (∀ k z, α (integerDeck (ord i) k z) = c₀ + integerDeck (ord i) k (α z - c₀)) →
          let P₀ := Matrix.of (fun i j : Fin 4 => (L (eᵢ j)) i)
          let G := fun z => P₀ᵀ * (g (α z) * P₀)
          ∀ T : Set E4, IsOpen T → 0 ∈ T → G 0 = 1 →
          ContDiffOn ℝ ∞ G T → (∀ z ∈ T, (G z).PosDef) →
          α '' T ⊆ Ω →
          let η := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (d x))
          ∀ q₀ q : E4 → NativeP S,
            (Sum.elim (fun a : (NativeP S) => q₀ = (X a).symm)
            (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart,
              q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) i) →
            Set.EqOn q q₀ D → Measurable q → η.map q = S.measure.restrict W →
        AEMeasurable d (volume.restrict Ω) ∧
        (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, 0 ≤ d y) ∧
        ContinuousOn d (Metric.closedBall c₀ (R / 2)) ∧
        (∀ y ∈ Metric.closedBall c₀ (R / 2), 0 < d y) ∧
        MeasurableSet W ∧ (∀ᵐ y ∂(volume : Measure (Model 4)).restrict Ω, y ∈ D) ∧
          ∃ (Γ : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) ×
              (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))) (hfin : Fintype Γ),
            letI : Fintype Γ := hfin
            let O := fun γ : Γ => γ.val.1.toHomeomorph
            (∀ δ γ : Γ, ∀ y : Model 4, O δ (O γ y) = O (δ * γ) y) ∧
            (∀ δ, MeasurePreserving (O δ) volume volume) ∧
            (∀ δ, O δ '' Ω = Ω) ∧
            (∀ δ, MapsTo (O δ) D D) ∧
            (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) ∧
            let D₁ := fun z : Model 4 => ∑ δ : Γ, d ((O δ).symm (α z))
            let ρ := fun z => D₁ z / D₁ 0
            (∀ δ, ContDiffOn ℝ ∞ (fun z => d ((O δ).symm (α z))) T) ∧
            0 < D₁ 0 ∧ ρ 0 = 1 ∧ ContDiffOn ℝ ∞ ρ T ∧ (∀ z ∈ T, 0 < ρ z) ∧
            ∃ C : ℝ≥0∞, C ≠ (⊤ : ℝ≥0∞) ∧ ∃ r : ℝ, 0 < r ∧
            Metric.closedBall 0 r ⊆ T ∧
            α '' Metric.closedBall 0 r ⊆ Metric.ball c₀ (R / 2) ∧
            ∀ U₀ V W₁ : Set E4,
              IsOpen U₀ → IsOpen V → IsOpen W₁ →
              U₀ ⊆ T → W₁ ⊆ Metric.ball 0 r → V ⊆ W₁ → W₁ ⊆ U₀ →
              volume.restrict V = volume.restrict U₀ →
              α '' W₁ ⊆ D →
              let Q := q ∘ α
              MapsTo Q W₁ U →
              (∀ z ∈ W₁, actualCompletedHeight disk (Q z).val ∈ Ioo (5 / 2) (129 / 32)) →
              ∀ t₀ : ℕ → ℕ, (∀ n, 3 ≤ t₀ n) →
              let a := fun n => (t₀ n : ℝ) - 1
              let b := fun n => (t₀ n : ℝ) + 2
              let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
              let π₀ := fun (n : ℕ) (z : E4) => ((θ (Q z)).1 + s n, (θ (Q z)).2)
              let χ := fun (n : ℕ) (z : E4) => ((π₀ n z).1, σ (π₀ n z).2)
              ∀ f : ℕ → NativeP S → NativeP S,
              (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) U) →
              (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
                ∀ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
                  (f n (ASDGeometry.endPoint S.completion e z hz)).val =
                    ASDGeometry.openEndMap (d := disk) e
                      (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z)) →
              ∀ M' : E4 → Matrix (Fin 4) (Fin 4) ℝ,
              (∀ n, ∀ z ∈ W₁, ∀ J : E4 ≃L[ℝ] F,
                let ψ := J.symm ∘ χ n
                ∀ i, fderiv ℝ ψ z (eᵢ i) =
                  ∑ k, M' z k i • J.symm (E k (π₀ n z).2)) →
              ∀ n,
              let τ := fun p : ℝ × EndBase K e => (p.1 + s n, p.2)
              let ξ := τ ∘ θ
              let slabMeasure := ((volume : Measure ℝ).restrict (Icc (a n) (b n))).prod (endBaseVolume K ν e)
              let W' := W ∩ (U ∩ ξ ⁻¹' (Icc (a n) (b n) ×ˢ univ))
              let endRead := ξ ∘ Q
              MapsTo Q W₁ W ∧ ContinuousOn Q W₁ ∧
              MeasurableSet W' ∧ W' ⊆ W ∧ Measurable ξ ∧ InjOn ξ W' ∧
              MapsTo Q W₁ W' ∧ Measurable endRead ∧ ContinuousOn endRead W₁ ∧
              MapsTo endRead W₁ (Ioo (a n) (b n) ×ˢ univ) ∧
              Measure.map endRead (volume.restrict W₁) ≤ C • slabMeasure ∧
              Measure.map ξ (S.measure.restrict W') = slabMeasure.restrict (ξ '' W') ∧
              let χπ := fun z => ((endRead z).1, σ (endRead z).2)
              ContDiffOn ℝ ∞ χπ W₁ ∧
              (∀ x ∈ W₁, ∀ y ∈ W₁, χπ x = χπ y ↔ Q x = Q y) ∧
              (∀ z ∈ W₁, ∃ D' : E4 ≃L[ℝ] F, HasFDerivAt χπ (D' : E4 →L[ℝ] F) z) ∧
              (∀ z ∈ W₁, (M' z)ᵀ * M' z = t ^ 2 • G z) ∧
            let κ := fun (δ : Γ) (z : Model 4) => α.symm (O δ (α z))
            (∀ δ, ContinuousOn (fun z => d ((O δ).symm (α z))) W₁) ∧
            (∀ δ, ContDiff ℝ 1 (κ δ)) ∧
            (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) ∧
            (∀ x ∈ W₁, ∀ y ∈ W₁, χπ x = χπ y ↔ ∃ δ, κ δ x = y) ∧
              α '' V ⊆ D ∧ MapsTo Q V W' ∧
              MapsTo endRead V (Ioo (a n) (b n) ×ˢ univ) ∧
              Measure.map endRead (volume.restrict V) ≤ C • slabMeasure ∧
              (∀ᵐ z ∂(volume : Measure E4).restrict U₀,
                0 < ρ z ∧ z ∈ V ∧ α z ∈ D ∧ Q z ∈ W') := one_column_reading_recovers_the_whole_metric_on_every_sample_window.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneColumnReadingRecoversTheWholeMetricOnEverySampleWindow
