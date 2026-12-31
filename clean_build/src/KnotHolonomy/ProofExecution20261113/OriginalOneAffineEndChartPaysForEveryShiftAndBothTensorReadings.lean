import KnotHolonomy.ProofExecution20261113.OriginalOneBaseChartAndItsTrueCenterSupplyTheWholeSlabMeasure
import KnotHolonomy.ProofExecution20261113.OriginalTheActualWeakWindowSuppliesBothVersionsOfTheSameLocalGram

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
open OriginalOneBaseChartAndItsTrueCenterSupplyTheWholeSlabMeasure
open OriginalTheActualWeakWindowSuppliesBothVersionsOfTheSameLocalGram

namespace KnotHolonomy.ProofExecution20261113.OriginalOneAffineEndChartPaysForEveryShiftAndBothTensorReadings

universe u

private theorem small_diagonal
    (G : E4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hG : ContinuousAt G 0) (hId : G 0 = 1) :
    ∀ᶠ z in 𝓝 (0 : E4), ∀ i, G z i i < 2 := by
  apply eventually_all.mpr
  intro i
  have hentry : ContinuousAt (fun z => G z i i) 0 :=
    (continuous_id.matrix_elem i i).continuousAt.comp hG
  have hzero : G 0 i i < 2 := by
    rw [hId, Matrix.one_apply_eq]
    norm_num
  exact hentry.tendsto.eventually (gt_mem_nhds hzero)

private theorem scaled_diagonal
    {t a : ℝ} (ht : 0 < t) (ht₁ : t < 1) (ha : a < 2) :
    t ^ 2 * a ≤ (2 : ℝ) ^ 2 := by
  have ht₂ : t ^ 2 ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left ht₁.le ht.le
    rw [mul_one, ← sq] at hm
    exact hm.trans ht₁.le
  calc
    t ^ 2 * a ≤ t ^ 2 * 2 := mul_le_mul_of_nonneg_left ha.le (sq_nonneg _)
    _ ≤ 1 * 2 := mul_le_mul_of_nonneg_right ht₂ (by norm_num)
    _ ≤ (2 : ℝ) ^ 2 := by norm_num

private theorem common_radius
    (c₀ : E4) (Pscale : E4 ≃L[ℝ] E4)
    (R t : ℝ) (hR : 0 < R) (ht : 0 < t) (ht₁ : t < 1)
    (G : E4 → Matrix (Fin 4) (Fin 4) ℝ)
    (T : Set E4) (hT : IsOpen T) (hzero : 0 ∈ T)
    (hId : G 0 = 1) (hsmooth : ContDiffOn ℝ ∞ G T) :
    let α := actualAffineCoordinateEquiv c₀ Pscale
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall 0 r ⊆ T ∧
      α '' Metric.closedBall 0 r ⊆ Metric.ball c₀ (R / 2) ∧
      ∀ z ∈ Metric.closedBall 0 r, ∀ i, t ^ 2 * G z i i ≤ (2 : ℝ) ^ 2 := by
  intro α
  have hn : T ∈ 𝓝 (0 : E4) := hT.mem_nhds hzero
  have hc : ContinuousAt G 0 := hsmooth.continuousOn.continuousAt hn
  have hdiag := small_diagonal G hc hId
  have hcenter : α 0 = c₀ := by
    change c₀ + Pscale 0 = c₀
    rw [map_zero, add_zero]
  have hball : Metric.ball c₀ (R / 2) ∈ 𝓝 (α 0) := by
    rw [hcenter]
    exact Metric.ball_mem_nhds _ (half_pos hR)
  have hpre : α ⁻¹' Metric.ball c₀ (R / 2) ∈ 𝓝 (0 : E4) :=
    α.continuous.continuousAt.preimage_mem_nhds hball
  have hall : T ∩ (α ⁻¹' Metric.ball c₀ (R / 2) ∩
      {z | ∀ i, G z i i < 2}) ∈ 𝓝 (0 : E4) :=
    inter_mem hn (inter_mem hpre hdiag)
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hall
  refine ⟨r, hr, fun _ hz => (hsub hz).1, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hsub hz).2.1
  · intro z hz i
    exact scaled_diagonal ht ht₁ ((hsub hz).2.2 i)

private theorem entries_on_subwindow
    (G : E4 → Matrix (Fin 4) (Fin 4) ℝ)
    {T V : Set E4} (hT : IsOpen T) (hsmooth : ContDiffOn ℝ ∞ G T)
    (hVT : V ⊆ T) :
    ∀ i j, ContinuousOn (fun z => G z i j) V := by
  intro i j z hz
  have hc := hsmooth.continuousOn.continuousAt (hT.mem_nhds (hVT hz))
  have he : ContinuousAt (fun z => G z i j) z :=
    (continuous_id.matrix_elem i j).continuousAt.comp hc
  exact he.continuousWithinAt

theorem one_affine_end_chart_pays_for_every_shift_and_both_tensor_readings :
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
    one_base_chart_and_its_true_center_supply_the_whole_slab_measure S hG hν e c hc
  refine ⟨θ, hm, hθ, hU, hcont, ?_⟩
  intro i R charts X ctr c₀ Ω W D ρ haxis hR hρ hpos hW
    Y F I B σ jEnd E χ₀ dχ Fₖ I₀ eᵢ x Fraw sgn g A D₀ hraw
    L Pscale t ht ht₁ hscale α P₀ G T hT hzero hId hsmooth hpd
    η q₀ q hread heq hq hqmap
  obtain ⟨C, hC, hslabs⟩ :=
    hcharts i R haxis hR hρ hpos hW Pscale q₀ q hread heq hq hqmap
  obtain ⟨r, hr, hrT, hrα, hdiag⟩ :=
    common_radius c₀ Pscale R t hR ht ht₁ G T hT hzero hId hsmooth
  have hα : (α : E4 → E4) = fun z => c₀ + t • L z := by
    funext z
    change c₀ + Pscale z = c₀ + t • L z
    rw [hscale]
  refine ⟨C, hC, r, hr, hrT, hrα, ?_⟩
  intro s a b V τ ξ slabMeasure W' Q endRead hs f hf hshift hV hVr hD hQU htime
  have hVc : V ⊆ Metric.closedBall 0 r := hVr.trans Metric.ball_subset_closedBall
  have hVT : V ⊆ T := hVc.trans hrT
  have hsmall : α '' V ⊆ Metric.ball c₀ (R / 2) :=
    (Set.image_mono hVc).trans hrα
  refine ⟨hslabs s a b V hsmall hD hQU htime, ?_⟩
  intro Q₀ d dQ₀ χπ
  have hpre : V ⊆ α ⁻¹' D := by
    intro z hz
    exact hD ⟨z, hz, rfl⟩
  have hentry := entries_on_subwindow G hT hsmooth hVT
  have hbound : ∀ z ∈ V, ∀ i, t ^ 2 * G z i i ≤ (2 : ℝ) ^ 2 :=
    fun _ hz => hdiag _ (hVc hz)
  have hclock : ∀ z ∈ V, endRead z = ((θ (Q z)).1 + s, (θ (Q z)).2) :=
    fun _ _ => rfl
  have hlocal :=
    the_actual_weak_window_supplies_both_versions_of_the_same_local_gram
      S hν e c hc θ hθ hG s hs f hf hshift x Fraw i R sgn g A D₀ hraw
      q₀ q hread heq c₀ t L ht
  rw [← hα] at hlocal
  obtain ⟨M, hQQ, hχ, hinj, hM, hpoint⟩ :=
    hlocal V 2 hV hpre hQU (by norm_num) hentry hbound endRead hclock
  refine ⟨M, hQQ, hχ, hinj, hM, ?_⟩
  intro z hz D'
  obtain ⟨hder, hinv, hfU, hfθ, hgram, hcols, hframe, hleft, htensor⟩ := hpoint z hz
  have hunit : IsUnit (G z).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hpd z (hVT hz)).isUnit
  have hcancel : (G z)⁻¹ * G z = 1 :=
    Matrix.nonsing_inv_mul _ hunit
  exact ⟨hder, hinv, hfU, hfθ, hgram, hcols, hframe, hleft,
    hleft (G z)⁻¹ hcancel, htensor⟩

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
                  let p := Q₀ z
                  let R' := originalActualAdjointEndCoefficientLinear S.bundle e
                  ∀ (A : ASDAdjoint.CovariantTensor S.bundle 1) (r : ℝ) (i : Fin 4),
                    R' p (A p ![dQ₀ z (eᵢ i)]) =
                      ∑ k, M z k i • R' p (A p ![Fₖ p k]) ∧
                    R' p (r • originalActualAdjointTensorPullback S.bundle S.adjoint e f A p
                      ![dQ₀ z (eᵢ i)]) =
                      r • ∑ k, M z k i • R' (f p) (A (f p) ![Fₖ (f p) k]) := one_affine_end_chart_pays_for_every_shift_and_both_tensor_readings.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneAffineEndChartPaysForEveryShiftAndBothTensorReadings
