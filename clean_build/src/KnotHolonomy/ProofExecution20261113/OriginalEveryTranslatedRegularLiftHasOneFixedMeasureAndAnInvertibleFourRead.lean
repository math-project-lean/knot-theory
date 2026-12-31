import KnotHolonomy.ProofExecution20261113.OriginalOneAffineEndChartPaysForEveryShiftAndBothTensorReadings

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
open OriginalOneAffineEndChartPaysForEveryShiftAndBothTensorReadings

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryTranslatedRegularLiftHasOneFixedMeasureAndAnInvertibleFourRead

universe u

private theorem transport_read
    (χπ : E4 → ℝ × Model 3) (z : E4)
    (eᵢ : Fin 4 → E4) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (E : Fin 4 → ℝ × Model 3)
    (hs : ContDiffAt ℝ 1 χπ z)
    (hi : (fderiv ℝ χπ z).IsInvertible)
    (he : ∀ i, fderiv ℝ χπ z (eᵢ i) = ∑ k, M k i • E k)
    (J : E4 ≃L[ℝ] (ℝ × Model 3)) :
    let χ := J.symm ∘ χπ
    ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible ∧
    fderiv ℝ χ z = J.symm.toContinuousLinearMap.comp (fderiv ℝ χπ z) ∧
    ∀ i, fderiv ℝ χ z (eᵢ i) = ∑ k, M k i • J.symm (E k) := by
  intro χ
  have houter : ContDiff ℝ 1 J.symm := J.symm.toContinuousLinearMap.contDiff
  have hc : ContDiffAt ℝ 1 χ z := houter.contDiffAt.comp z hs
  have hd : HasFDerivAt χ (J.symm.toContinuousLinearMap.comp (fderiv ℝ χπ z)) z :=
    J.symm.toContinuousLinearMap.hasFDerivAt.comp z
      hs.differentiableAt_one.hasFDerivAt
  refine ⟨hc, ?_, hd.fderiv, ?_⟩
  · rw [hd.fderiv]
    exact ContinuousLinearMap.isInvertible_equiv_comp.mpr hi
  · intro i
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, he i, map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul J.symm.toContinuousLinearMap (M k i) (E k)

theorem every_translated_regular_lift_has_one_fixed_measure_and_an_invertible_four_read :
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
              (MapsTo Q V W ∧ ContinuousOn Q V ∧
              MeasurableSet W' ∧ W' ⊆ W ∧ Measurable ξ ∧ InjOn ξ W' ∧
              MapsTo Q V W' ∧ Measurable endRead ∧ ContinuousOn endRead V ∧
              MapsTo endRead V (Ioo a b ×ˢ univ) ∧
              Measure.map endRead (volume.restrict V) ≤ C • slabMeasure ∧
              Measure.map ξ (S.measure.restrict W') = slabMeasure.restrict (ξ '' W') ∧
              Measure.QuasiMeasurePreserving Q (volume.restrict V) S.measure ∧
              ∀ (U : Set (NativeP S)) (R : (NativeP S) → Prop), IsOpen U →
                (∀ p ∈ U, ∃ (a : (NativeP S)) (O : Set (Model 4)) (α : Model 4 → Model 4),
                  let c := extChartAt (𝓡 4) a
                  IsOpen O ∧ DifferentiableOn ℝ α O ∧ IsOpen (α '' O) ∧
                  α '' O ⊆ c.target ∧ p ∈ c.source ∧ c p ∈ α '' O ∧
                  (∀ᵐ z ∂volume.restrict O, R (c.symm (α z)))) →
                ∀ (D T : Set (NativeP S)) (f : (NativeP S) → (NativeP S)),
                  let push : (NativeP S) → NativeP S := by classical exact D.piecewise f id
                  MeasurePreserving push (S.measure.restrict D) (S.measure.restrict T) →
                  ∀ᵐ z ∂volume.restrict V,
                    (Q z ∈ U → R (Q z)) ∧
                    (Q z ∈ D → f (Q z) ∈ U → R (f (Q z)))) ∧
              let Q₀ := q₀ ∘ α
              let d := fun y => (mfderiv I₀ (𝓡 4) q₀ y).comp
                (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
              let dQ₀ := fun z => (mfderiv I₀ (𝓡 4) Q₀ z).comp
                (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
              let χπ := fun z => ((endRead z).1, σ (endRead z).2)
              ∃ M : E4 → Matrix (Fin 4) (Fin 4) ℝ,
                Set.EqOn Q Q₀ V ∧ ContDiffOn ℝ ∞ χπ V ∧
                (∀ x ∈ V, ∀ y ∈ V, χπ x = χπ y ↔ Q x = Q y) ∧
                (∀ k i, ContinuousOn (fun z => M z k i) V) ∧
                ∀ z ∈ V,
                  let D' := fderiv ℝ χπ z
                  D' = (dχ (Q₀ z)).comp (dQ₀ z) ∧ D'.IsInvertible ∧
                  f (Q₀ z) ∈ U ∧ θ (f (Q₀ z)) = endRead z ∧
                  (M z)ᵀ * M z = t ^ 2 • G z ∧
                  (∀ i, ∑ k, (M z k i) ^ 2 ≤ (2 : ℝ) ^ 2) ∧
                  (∀ i, dQ₀ z (eᵢ i) = t • ∑ k, P₀ k i • d (α z) (eᵢ k) ∧
                    dQ₀ z (eᵢ i) = ∑ k, M z k i • Fₖ (Q₀ z) k) ∧
                  (∀ G' : Matrix (Fin 4) (Fin 4) ℝ, G' * G z = 1 →
                    let R := Matrix.of (fun i k => (D'.inverse (E k (endRead z).2)) i)
                    R = (t ^ 2)⁻¹ • (G' * (M z)ᵀ) ∧ R * M z = 1 ∧
                    ∀ i, D' (eᵢ i) = ∑ k, M z k i • E k (endRead z).2) ∧
                  (let R := Matrix.of (fun i k => (D'.inverse (E k (endRead z).2)) i)
                   R = (t ^ 2)⁻¹ • ((G z)⁻¹ * (M z)ᵀ) ∧ R * M z = 1 ∧
                   ∀ i, D' (eᵢ i) = ∑ k, M z k i • E k (endRead z).2) ∧
                  ContDiffAt ℝ 1 χπ z ∧
                  (∀ J : E4 ≃L[ℝ] F,
                    let χ := J.symm ∘ χπ
                    ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible ∧
                    fderiv ℝ χ z = J.symm.toContinuousLinearMap.comp D' ∧
                    ∀ i, fderiv ℝ χ z (eᵢ i) =
                      ∑ k, M z k i • J.symm (E k (endRead z).2)) ∧
                  let p := Q₀ z
                  let R' := originalActualAdjointEndCoefficientLinear S.bundle e
                  ∀ (A : ASDAdjoint.CovariantTensor S.bundle 1) (r : ℝ) (i : Fin 4),
                    R' p (A p ![dQ₀ z (eᵢ i)]) =
                      ∑ k, M z k i • R' p (A p ![Fₖ p k]) ∧
                    R' p (r • originalActualAdjointTensorPullback S.bundle S.adjoint e f A p
                      ![dQ₀ z (eᵢ i)]) =
                      r • ∑ k, M z k i • R' (f p) (A (f p) ![Fₖ (f p) k]) := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hG hν e c hc j dEnd U
  obtain ⟨θ, hm, hθ, hU, hcont, hcharts⟩ :=
    one_affine_end_chart_pays_for_every_shift_and_both_tensor_readings S hG hν e c hc
  refine ⟨θ, hm, hθ, hU, hcont, ?_⟩
  intro i R charts X ctr c₀ Ω W D ρ haxis hR hρ hpos hW
    Y F I B σ jEnd E χ₀ dχ Fₖ I₀ eᵢ x Fraw sgn g A D₀ hraw
    L Pscale t ht ht₁ hscale α P₀ G T hT hzero hId hsmooth hpd
    η q₀ q hread heq hq hqmap
  obtain ⟨C, hC, r, hr, hrT, hrα, hslabs⟩ :=
    hcharts i R haxis hR hρ hpos hW x Fraw sgn g A D₀ hraw
      L Pscale t ht ht₁ hscale T hT hzero hId hsmooth hpd q₀ q hread heq hq hqmap
  refine ⟨C, hC, r, hr, hrT, hrα, ?_⟩
  intro s a b V τ ξ slabMeasure W' Q endRead hs f hf hshift hV hVr hD hQU htime
  obtain ⟨hslab, hchart⟩ := hslabs s a b V hs f hf hshift hV hVr hD hQU htime
  refine ⟨hslab, ?_⟩
  intro Q₀ d dQ₀ χπ
  obtain ⟨M, hQQ, hχ, hinj, hM, hpoint⟩ := hchart
  refine ⟨M, hQQ, hχ, hinj, hM, ?_⟩
  intro z hz D'
  obtain ⟨hder, hinv, hfU, hfθ, hgram, hcols, hframe, hleft, hactual, htensor⟩ :=
    hpoint z hz
  have hsχ : ContDiffAt ℝ 1 χπ z := (hχ.contDiffAt (hV.mem_nhds hz)).of_le (by simp)
  refine ⟨hder, hinv, hfU, hfθ, hgram, hcols, hframe, hleft, hactual,
    hsχ, ?_, htensor⟩
  exact transport_read χπ z eᵢ (M z) (fun k => E k (endRead z).2) hsχ hinv hactual.2.2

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
              (MapsTo Q V W ∧ ContinuousOn Q V ∧
              MeasurableSet W' ∧ W' ⊆ W ∧ Measurable ξ ∧ InjOn ξ W' ∧
              MapsTo Q V W' ∧ Measurable endRead ∧ ContinuousOn endRead V ∧
              MapsTo endRead V (Ioo a b ×ˢ univ) ∧
              Measure.map endRead (volume.restrict V) ≤ C • slabMeasure ∧
              Measure.map ξ (S.measure.restrict W') = slabMeasure.restrict (ξ '' W') ∧
              Measure.QuasiMeasurePreserving Q (volume.restrict V) S.measure ∧
              ∀ (U : Set (NativeP S)) (R : (NativeP S) → Prop), IsOpen U →
                (∀ p ∈ U, ∃ (a : (NativeP S)) (O : Set (Model 4)) (α : Model 4 → Model 4),
                  let c := extChartAt (𝓡 4) a
                  IsOpen O ∧ DifferentiableOn ℝ α O ∧ IsOpen (α '' O) ∧
                  α '' O ⊆ c.target ∧ p ∈ c.source ∧ c p ∈ α '' O ∧
                  (∀ᵐ z ∂volume.restrict O, R (c.symm (α z)))) →
                ∀ (D T : Set (NativeP S)) (f : (NativeP S) → (NativeP S)),
                  let push : (NativeP S) → NativeP S := by classical exact D.piecewise f id
                  MeasurePreserving push (S.measure.restrict D) (S.measure.restrict T) →
                  ∀ᵐ z ∂volume.restrict V,
                    (Q z ∈ U → R (Q z)) ∧
                    (Q z ∈ D → f (Q z) ∈ U → R (f (Q z)))) ∧
              let Q₀ := q₀ ∘ α
              let d := fun y => (mfderiv I₀ (𝓡 4) q₀ y).comp
                (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
              let dQ₀ := fun z => (mfderiv I₀ (𝓡 4) Q₀ z).comp
                (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
              let χπ := fun z => ((endRead z).1, σ (endRead z).2)
              ∃ M : E4 → Matrix (Fin 4) (Fin 4) ℝ,
                Set.EqOn Q Q₀ V ∧ ContDiffOn ℝ ∞ χπ V ∧
                (∀ x ∈ V, ∀ y ∈ V, χπ x = χπ y ↔ Q x = Q y) ∧
                (∀ k i, ContinuousOn (fun z => M z k i) V) ∧
                ∀ z ∈ V,
                  let D' := fderiv ℝ χπ z
                  D' = (dχ (Q₀ z)).comp (dQ₀ z) ∧ D'.IsInvertible ∧
                  f (Q₀ z) ∈ U ∧ θ (f (Q₀ z)) = endRead z ∧
                  (M z)ᵀ * M z = t ^ 2 • G z ∧
                  (∀ i, ∑ k, (M z k i) ^ 2 ≤ (2 : ℝ) ^ 2) ∧
                  (∀ i, dQ₀ z (eᵢ i) = t • ∑ k, P₀ k i • d (α z) (eᵢ k) ∧
                    dQ₀ z (eᵢ i) = ∑ k, M z k i • Fₖ (Q₀ z) k) ∧
                  (∀ G' : Matrix (Fin 4) (Fin 4) ℝ, G' * G z = 1 →
                    let R := Matrix.of (fun i k => (D'.inverse (E k (endRead z).2)) i)
                    R = (t ^ 2)⁻¹ • (G' * (M z)ᵀ) ∧ R * M z = 1 ∧
                    ∀ i, D' (eᵢ i) = ∑ k, M z k i • E k (endRead z).2) ∧
                  (let R := Matrix.of (fun i k => (D'.inverse (E k (endRead z).2)) i)
                   R = (t ^ 2)⁻¹ • ((G z)⁻¹ * (M z)ᵀ) ∧ R * M z = 1 ∧
                   ∀ i, D' (eᵢ i) = ∑ k, M z k i • E k (endRead z).2) ∧
                  ContDiffAt ℝ 1 χπ z ∧
                  (∀ J : E4 ≃L[ℝ] F,
                    let χ := J.symm ∘ χπ
                    ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible ∧
                    fderiv ℝ χ z = J.symm.toContinuousLinearMap.comp D' ∧
                    ∀ i, fderiv ℝ χ z (eᵢ i) =
                      ∑ k, M z k i • J.symm (E k (endRead z).2)) ∧
                  let p := Q₀ z
                  let R' := originalActualAdjointEndCoefficientLinear S.bundle e
                  ∀ (A : ASDAdjoint.CovariantTensor S.bundle 1) (r : ℝ) (i : Fin 4),
                    R' p (A p ![dQ₀ z (eᵢ i)]) =
                      ∑ k, M z k i • R' p (A p ![Fₖ p k]) ∧
                    R' p (r • originalActualAdjointTensorPullback S.bundle S.adjoint e f A p
                      ![dQ₀ z (eᵢ i)]) =
                      r • ∑ k, M z k i • R' (f p) (A (f p) ![Fₖ (f p) k]) := every_translated_regular_lift_has_one_fixed_measure_and_an_invertible_four_read.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryTranslatedRegularLiftHasOneFixedMeasureAndAnInvertibleFourRead
