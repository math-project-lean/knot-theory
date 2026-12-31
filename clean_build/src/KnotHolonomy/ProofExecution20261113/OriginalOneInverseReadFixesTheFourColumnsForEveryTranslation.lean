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

namespace KnotHolonomy.ProofExecution20261113.OriginalOneInverseReadFixesTheFourColumnsForEveryTranslation

universe u

private theorem same_columns
    (D₀ D₁ D : E4 →L[ℝ] (ℝ × Model 3))
    (E : Fin 4 → ℝ × Model 3)
    (M₀ M₁ : Matrix (Fin 4) (Fin 4) ℝ)
    (hd₀ : D₀ = D) (hd₁ : D₁ = D)
    (h₀ : Matrix.of (fun i k => (D₀.inverse (E k)) i) * M₀ = 1)
    (h₁ : Matrix.of (fun i k => (D₁.inverse (E k)) i) * M₁ = 1) :
    M₀ = M₁ := by
  rw [hd₀] at h₀
  rw [hd₁] at h₁
  exact (Matrix.inv_eq_right_inv h₀).symm.trans (Matrix.inv_eq_right_inv h₁)

theorem one_inverse_read_fixes_the_four_columns_for_every_translation :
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
      ∃ θ : NativeP S → ℝ × EndBase K e,
        Measurable θ ∧ (∀ x, θ (j x) = dEnd x) ∧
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
        let I := 𝓘(ℝ, F)
        let B := Y × ↥Completion.PositiveTime
        let σ := fun y : Y =>
          stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
        let jEnd := actualEndMap S.completion e
        let E : Fin 4 → Y → F :=
          Fin.cons (fun _ => (1, 0)) (fun k y =>
            (0, mfderiv (𝓡 3) (𝓡 3) σ y
              (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
        let χ₀ := fun q : NativeP S => ((θ q).1, σ (θ q).2)
        let dχ : NativeP S → Model 4 →L[ℝ] F :=
          fun q => mfderiv (𝓡 4) I χ₀ q
        let Fₖ := fun q i => (dχ q).inverse (E i (θ q).2)
        let I₀ := 𝓘(ℝ, Model 4)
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
            ∀ (s a b : ℕ → ℝ) (V : Set E4) (f : ℕ → NativeP S → NativeP S),
              let Q := q ∘ α
              let Q₀ := q₀ ∘ α
              let d := fun y => (mfderiv I₀ (𝓡 4) q₀ y).comp
                (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
              let dQ₀ := fun z => (mfderiv I₀ (𝓡 4) Q₀ z).comp
                (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
              let π₀ := fun (n : ℕ) (z : E4) => ((θ (Q z)).1 + s n, (θ (Q z)).2)
              let χ := fun (n : ℕ) (z : E4) => ((π₀ n z).1, σ (π₀ n z).2)
              IsOpen V → V ⊆ Metric.ball 0 r → α '' V ⊆ D →
              MapsTo Q V U →
              ∀ hs : (∀ n, 0 ≤ s n),
              (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) U) →
              (∀ n (p : B) (hp : 1 < p.2.val),
                f n (jEnd p) = jEnd (p.1, ⟨p.2.val + s n, by
                  change 0 < p.2.val + s n
                  exact add_pos_of_pos_of_nonneg (lt_trans zero_lt_one hp) (hs n)⟩)) →
              (∀ n, ∀ z ∈ V, (π₀ n z).1 ∈ Ioo (a n) (b n)) →
              Measure.QuasiMeasurePreserving Q (volume.restrict V) S.measure ∧
              Set.EqOn Q Q₀ V ∧ MapsTo Q₀ V U ∧
              ∃ M : E4 → Matrix (Fin 4) (Fin 4) ℝ,
                (∀ k i, ContinuousOn (fun z => M z k i) V) ∧
                (∀ z ∈ V, ∀ j, ∑ k, (M z k j) ^ 2 ≤ (2 : ℝ) ^ 2) ∧
                (∀ z ∈ V, ∀ j,
                  dQ₀ z (eᵢ j) = t • ∑ k, P₀ k j • d (α z) (eᵢ k) ∧
                  dQ₀ z (eᵢ j) = ∑ k, M z k j • Fₖ (Q₀ z) k) ∧
                ∀ n, Measurable (π₀ n) ∧ ContinuousOn (π₀ n) V ∧
                  Measure.map (π₀ n) (volume.restrict V) ≤ C •
                    (((volume : Measure ℝ).restrict (Icc (a n) (b n))).prod (endBaseVolume K ν e)) ∧
                  ∀ z ∈ V,
                    let p := Q₀ z
                    f n p ∈ U ∧ θ (f n p) = π₀ n z ∧ (π₀ n z).2 = (θ p).2 ∧
                    (∀ J : E4 ≃L[ℝ] F,
                      let ψ := J.symm ∘ χ n
                      ContDiffAt ℝ 1 ψ z ∧ (fderiv ℝ ψ z).IsInvertible ∧
                      fderiv ℝ ψ z = J.symm.toContinuousLinearMap.comp (fderiv ℝ (χ n) z) ∧
                      ∀ i, fderiv ℝ ψ z (eᵢ i) =
                        ∑ k, M z k i • J.symm (E k (π₀ n z).2)) ∧
                    let R' := originalActualAdjointEndCoefficientLinear S.bundle e
                    ∀ (A₁ : ASDAdjoint.CovariantTensor S.bundle 1) (j : Fin 4),
                      R' p (originalActualAdjointTensorPullback S.bundle S.adjoint e
                        (f n) A₁ p ![dQ₀ z (eᵢ j)]) =
                        ∑ k, M z k j • R' (f n p) (A₁ (f n p) ![Fₖ (f n p) k]) := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hG hν e c hc j dEnd U
  obtain ⟨θ, hm, hθ, hU, hcont, hcharts⟩ :=
    every_translated_regular_lift_has_one_fixed_measure_and_an_invertible_four_read S hG hν e c hc
  refine ⟨θ, hm, hθ, hU, hcont, ?_⟩
  intro i R charts X ctr c₀ Ω W D ρ haxis hR hρ hpos hW
    Y F I B σ jEnd E χ₀ dχ Fₖ I₀ eᵢ x Fraw sgn g A D₀ hraw
    L Pscale t ht ht₁ hscale α P₀ G T hT hzero hId hsmooth hpd
    η q₀ q hread heq hq hqmap
  obtain ⟨C, hC, r, hr, hrT, hrα, hslabs⟩ :=
    hcharts i R haxis hR hρ hpos hW x Fraw sgn g A D₀ hraw
      L Pscale t ht ht₁ hscale T hT hzero hId hsmooth hpd q₀ q hread heq hq hqmap
  refine ⟨C, hC, r, hr, hrT, hrα, ?_⟩
  intro s a b V f Q Q₀ d dQ₀ π₀ χ hV hVr hD hQU hs hf hshift htime
  obtain ⟨hbase, hchart⟩ :=
    hslabs (s 0) (a 0) (b 0) V (hs 0) (f 0) (hf 0) (hshift 0)
      hV hVr hD hQU (htime 0)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hmeasure, _⟩ := hbase
  obtain ⟨M, hQQ, _, _, hM, hpoint⟩ := hchart
  have hQ₀U : MapsTo Q₀ V U := by
    intro z hz
    have hlocal : Q z = Q₀ z := hQQ hz
    rw [← hlocal]
    exact hQU hz
  refine ⟨hmeasure, hQQ, hQ₀U, M, hM, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨_, _, _, _, _, hcols, _⟩ := hpoint z hz
    exact hcols
  · intro z hz
    obtain ⟨_, _, _, _, _, _, hframe, _⟩ := hpoint z hz
    exact hframe
  · intro n
    obtain ⟨hslab, hreadn⟩ :=
      hslabs (s n) (a n) (b n) V (hs n) (f n) (hf n) (hshift n)
        hV hVr hD hQU (htime n)
    obtain ⟨_, _, _, _, _, _, _, hmeas, hcnt, _, hbound, _⟩ := hslab
    obtain ⟨Mₙ, _, _, _, _, hpointn⟩ := hreadn
    refine ⟨hmeas, hcnt, hbound, ?_⟩
    intro z hz p
    obtain ⟨hd₀, _, _, _, _, _, _, _, hactual₀, _⟩ := hpoint z hz
    obtain ⟨hdₙ, _, hfU, hfθ, _, _, _, _, hactualₙ, _, hJ, htensor⟩ := hpointn z hz
    have hsecond : (π₀ n z).2 = (θ p).2 :=
      congrArg (fun q => (θ q).2) (hQQ hz)
    have hsame : M z = Mₙ z :=
      same_columns (fderiv ℝ (χ 0) z) (fderiv ℝ (χ n) z)
        ((dχ (Q₀ z)).comp (dQ₀ z)) (fun k => E k (θ (Q z)).2)
        (M z) (Mₙ z) hd₀ hdₙ hactual₀.2.1 hactualₙ.2.1
    refine ⟨hfU, hfθ, hsecond, ?_, ?_⟩
    · rw [hsame]
      exact hJ
    · intro R' A₁ j
      rw [hsame]
      have hpull := (htensor A₁ 1 j).2
      rw [one_smul, one_smul] at hpull
      exact hpull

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
      ∃ θ : NativeP S → ℝ × EndBase K e,
        Measurable θ ∧ (∀ x, θ (j x) = dEnd x) ∧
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
        let I := 𝓘(ℝ, F)
        let B := Y × ↥Completion.PositiveTime
        let σ := fun y : Y =>
          stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
        let jEnd := actualEndMap S.completion e
        let E : Fin 4 → Y → F :=
          Fin.cons (fun _ => (1, 0)) (fun k y =>
            (0, mfderiv (𝓡 3) (𝓡 3) σ y
              (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
        let χ₀ := fun q : NativeP S => ((θ q).1, σ (θ q).2)
        let dχ : NativeP S → Model 4 →L[ℝ] F :=
          fun q => mfderiv (𝓡 4) I χ₀ q
        let Fₖ := fun q i => (dχ q).inverse (E i (θ q).2)
        let I₀ := 𝓘(ℝ, Model 4)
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
            ∀ (s a b : ℕ → ℝ) (V : Set E4) (f : ℕ → NativeP S → NativeP S),
              let Q := q ∘ α
              let Q₀ := q₀ ∘ α
              let d := fun y => (mfderiv I₀ (𝓡 4) q₀ y).comp
                (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
              let dQ₀ := fun z => (mfderiv I₀ (𝓡 4) Q₀ z).comp
                (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
              let π₀ := fun (n : ℕ) (z : E4) => ((θ (Q z)).1 + s n, (θ (Q z)).2)
              let χ := fun (n : ℕ) (z : E4) => ((π₀ n z).1, σ (π₀ n z).2)
              IsOpen V → V ⊆ Metric.ball 0 r → α '' V ⊆ D →
              MapsTo Q V U →
              ∀ hs : (∀ n, 0 ≤ s n),
              (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) U) →
              (∀ n (p : B) (hp : 1 < p.2.val),
                f n (jEnd p) = jEnd (p.1, ⟨p.2.val + s n, by
                  change 0 < p.2.val + s n
                  exact add_pos_of_pos_of_nonneg (lt_trans zero_lt_one hp) (hs n)⟩)) →
              (∀ n, ∀ z ∈ V, (π₀ n z).1 ∈ Ioo (a n) (b n)) →
              Measure.QuasiMeasurePreserving Q (volume.restrict V) S.measure ∧
              Set.EqOn Q Q₀ V ∧ MapsTo Q₀ V U ∧
              ∃ M : E4 → Matrix (Fin 4) (Fin 4) ℝ,
                (∀ k i, ContinuousOn (fun z => M z k i) V) ∧
                (∀ z ∈ V, ∀ j, ∑ k, (M z k j) ^ 2 ≤ (2 : ℝ) ^ 2) ∧
                (∀ z ∈ V, ∀ j,
                  dQ₀ z (eᵢ j) = t • ∑ k, P₀ k j • d (α z) (eᵢ k) ∧
                  dQ₀ z (eᵢ j) = ∑ k, M z k j • Fₖ (Q₀ z) k) ∧
                ∀ n, Measurable (π₀ n) ∧ ContinuousOn (π₀ n) V ∧
                  Measure.map (π₀ n) (volume.restrict V) ≤ C •
                    (((volume : Measure ℝ).restrict (Icc (a n) (b n))).prod (endBaseVolume K ν e)) ∧
                  ∀ z ∈ V,
                    let p := Q₀ z
                    f n p ∈ U ∧ θ (f n p) = π₀ n z ∧ (π₀ n z).2 = (θ p).2 ∧
                    (∀ J : E4 ≃L[ℝ] F,
                      let ψ := J.symm ∘ χ n
                      ContDiffAt ℝ 1 ψ z ∧ (fderiv ℝ ψ z).IsInvertible ∧
                      fderiv ℝ ψ z = J.symm.toContinuousLinearMap.comp (fderiv ℝ (χ n) z) ∧
                      ∀ i, fderiv ℝ ψ z (eᵢ i) =
                        ∑ k, M z k i • J.symm (E k (π₀ n z).2)) ∧
                    let R' := originalActualAdjointEndCoefficientLinear S.bundle e
                    ∀ (A₁ : ASDAdjoint.CovariantTensor S.bundle 1) (j : Fin 4),
                      R' p (originalActualAdjointTensorPullback S.bundle S.adjoint e
                        (f n) A₁ p ![dQ₀ z (eᵢ j)]) =
                        ∑ k, M z k j • R' (f n p) (A₁ (f n p) ![Fₖ (f n p) k]) := one_inverse_read_fixes_the_four_columns_for_every_translation.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneInverseReadFixesTheFourColumnsForEveryTranslation
