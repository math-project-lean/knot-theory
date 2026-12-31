import KnotHolonomy.ProofExecution20261113.OriginalOneInverseReadFixesTheFourColumnsForEveryTranslation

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
open OriginalOneInverseReadFixesTheFourColumnsForEveryTranslation

namespace KnotHolonomy.ProofExecution20261113.OriginalTheMovingFourColumnsUseTheActualEndTranslationsAndTheSameMiddleBand

universe u

theorem the_moving_four_columns_use_the_actual_end_translations_and_the_same_middle_band :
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
        let _B := Y × ↥Completion.PositiveTime
        let σ := fun y : Y =>
          stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
        let _jEnd := actualEndMap S.completion e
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
            ∀ (t₀ : ℕ → ℕ) (a b : ℕ → ℝ) (V : Set E4) (f : ℕ → NativeP S → NativeP S),
              let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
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
              (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) U) →
              (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
                ∀ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
                  (f n (ASDGeometry.endPoint S.completion e z hz)).val =
                    ASDGeometry.openEndMap (d := disk) e
                      (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z)) →
              (∀ z ∈ V, actualCompletedHeight disk (Q z).val ∈ Ioo (5 / 2) (129 / 32)) →
              (∀ n, ∀ z ∈ V, actualCompletedHeight disk (Q z).val + s n ∈ Ioo (a n) (b n)) →
              Measure.QuasiMeasurePreserving Q (volume.restrict V) S.measure ∧
              Set.EqOn Q Q₀ V ∧ MapsTo Q₀ V U ∧
              MapsTo Q₀ V {p | p ∈ U ∧ 5 / 2 < actualCompletedHeight disk p.val ∧
                actualCompletedHeight disk p.val < 129 / 32} ∧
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
    one_inverse_read_fixes_the_four_columns_for_every_translation S hG hν e c hc
  refine ⟨θ, hm, hθ, hU, hcont, ?_⟩
  intro i R charts X ctr c₀ Ω W D ρ haxis hR hρ hpos hW
    Y F I B σ jEnd E χ₀ dχ Fₖ I₀ eᵢ x Fraw sgn g A D₀ hraw
    L Pscale t ht ht₁ hscale α P₀ G T hT hzero hId hsmooth hpd
    η q₀ q hread heq hq hqmap
  obtain ⟨C, hC, r, hr, hrT, hrα, hslabs⟩ :=
    hcharts i R haxis hR hρ hpos hW x Fraw sgn g A D₀ hraw
      L Pscale t ht ht₁ hscale T hT hzero hId hsmooth hpd q₀ q hread heq hq hqmap
  refine ⟨C, hC, r, hr, hrT, hrα, ?_⟩
  intro t₀ a b V f s Q Q₀ d dQ₀ π₀ χ hV hVr hD hQU hf hshift hmid htime
  have hs : ∀ n, 0 ≤ s n := fun _ => Nat.cast_nonneg _
  have hshift' : ∀ n (p : B) (hp : 1 < p.2.val),
      f n (jEnd p) = jEnd (p.1, ⟨p.2.val + s n, by
        change 0 < p.2.val + s n
        exact add_pos_of_pos_of_nonneg (lt_trans zero_lt_one hp) (hs n)⟩) := by
    intro n p hp
    apply Subtype.ext
    exact hshift n (p.1.val, p.2) hp
      (actual_boundary_cylinder_is_off_surface S.completion e p)
  have hheight : ∀ p ∈ U, (θ p).1 = actualCompletedHeight disk p.val := by
    intro p hp
    obtain ⟨y, hy⟩ := c.surjective ⟨p, hp⟩
    have hj : j y = p := congrArg Subtype.val hy
    have hval : (j y).val = canonicalEndPoint (disk := disk) e y := hc.1 y
    rw [← hj, hθ y, hval]
    exact (actualCompletedHeight_openEnd disk e
      (y.1.val, ⟨y.2.val, lt_trans (zero_lt_one : (0 : ℝ) < 1) y.2.property⟩)).symm
  have htime' : ∀ n, ∀ z ∈ V, (π₀ n z).1 ∈ Ioo (a n) (b n) := by
    intro n z hz
    change (θ (Q z)).1 + s n ∈ Ioo (a n) (b n)
    rw [hheight (Q z) (hQU hz)]
    exact htime n z hz
  obtain ⟨hmeasure, hQQ, hQ₀U, hmatrix⟩ :=
    hslabs s a b V f hV hVr hD hQU hs hf hshift' htime'
  refine ⟨hmeasure, hQQ, hQ₀U, ?_, hmatrix⟩
  intro z hz
  refine ⟨hQ₀U hz, ?_⟩
  have hlocal : Q z = Q₀ z := hQQ hz
  rw [← hlocal]
  exact hmid z hz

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
        let _B := Y × ↥Completion.PositiveTime
        let σ := fun y : Y =>
          stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
        let _jEnd := actualEndMap S.completion e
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
            ∀ (t₀ : ℕ → ℕ) (a b : ℕ → ℝ) (V : Set E4) (f : ℕ → NativeP S → NativeP S),
              let s := fun n => ((t₀ n - 3 : ℕ) : ℝ)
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
              (∀ n, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f n) U) →
              (∀ n (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
                ∀ hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk),
                  (f n (ASDGeometry.endPoint S.completion e z hz)).val =
                    ASDGeometry.openEndMap (d := disk) e
                      (originalCylinderTimeShift (s n) (Nat.cast_nonneg _) z)) →
              (∀ z ∈ V, actualCompletedHeight disk (Q z).val ∈ Ioo (5 / 2) (129 / 32)) →
              (∀ n, ∀ z ∈ V, actualCompletedHeight disk (Q z).val + s n ∈ Ioo (a n) (b n)) →
              Measure.QuasiMeasurePreserving Q (volume.restrict V) S.measure ∧
              Set.EqOn Q Q₀ V ∧ MapsTo Q₀ V U ∧
              MapsTo Q₀ V {p | p ∈ U ∧ 5 / 2 < actualCompletedHeight disk p.val ∧
                actualCompletedHeight disk p.val < 129 / 32} ∧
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
                        ∑ k, M z k j • R' (f n p) (A₁ (f n p) ![Fₖ (f n p) k]) := the_moving_four_columns_use_the_actual_end_translations_and_the_same_middle_band.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheMovingFourColumnsUseTheActualEndTranslationsAndTheSameMiddleBand
