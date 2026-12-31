import KnotHolonomy.ProofExecution20261113.OriginalOneInverseReadFixesTheFourColumnsForEveryTranslation
import KnotHolonomy.ProofExecution20261113.OriginalTheMetricAndSlabMeasureBelongToEveryActualColumnReading
import KnotHolonomy.ProofExecution20261113.OriginalOneOrthogonalSplitRemovesOnlyTheActualAffineAxisFromTheTwelveRows
import KnotHolonomy.ProofExecution20261113.OriginalBoundedPhysicalRowsSelectOneStrongGaugeWithoutASmallnessHypothesis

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
set_option maxRecDepth 180000
set_option maxHeartbeats 900000000
set_option synthInstance.maxHeartbeats 1500000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

local notation "E4" => AffineSpace4
open OriginalOneInverseReadFixesTheFourColumnsForEveryTranslation
open OriginalTheMetricAndSlabMeasureBelongToEveryActualColumnReading
open private actual_axis_split from
  KnotHolonomy.ProofExecution20261113.OriginalOneOrthogonalSplitRemovesOnlyTheActualAffineAxisFromTheTwelveRows
open private puncturedMeasure from
  KnotHolonomy.ProofExecution20261113.OriginalBoundedPhysicalRowsSelectOneStrongGaugeWithoutASmallnessHypothesis

namespace KnotHolonomy.ProofExecution20261113.OriginalZeroShiftColumnsOnTheActualSlab

universe u

/-- Only the regular chart has artificial axis points that carry physical
values. Its frame domain is the whole ball, even though compact tests will
omit that null plane. -/
private theorem regular_and_branched_domains
    (U D : Set E4) (α : E4 → E4) (Reg : Prop) (hU : IsOpen U)
    (h : ∀ z ∈ U, α z ∈ D ↔ Reg ∨ ASDGeometry.normalProjection z ≠ 0) :
    ∃ split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ),
      let Z := {z : E4 | (WithLp.ofLp (split z)).2 = 0}
      let V := U \ Z
      let W := U ∩ α ⁻¹' D
      Z = {z : E4 | ASDGeometry.normalProjection z = 0} ∧
      IsOpen V ∧ IsOpen W ∧ V ⊆ W ∧ W ⊆ U ∧
      volume.restrict V = volume.restrict U ∧ volume.restrict W = volume.restrict U := by
  obtain ⟨split, hsplit⟩ :=
    actual_axis_split (0 : E4) (ContinuousLinearEquiv.refl ℝ E4)
      (map_zero ASDGeometry.normalProjection)
  refine ⟨split, ?_⟩
  intro Z V W
  have he : Z = {z : E4 | ASDGeometry.normalProjection z = 0} := by
    simpa [Z] using hsplit
  obtain ⟨hv, hμ⟩ := puncturedMeasure split U hU
  have hvw : V ⊆ W := by
    intro z hz
    have hz' : z ∉ Z := hz.2
    rw [he] at hz'
    exact ⟨hz.1, (h z hz.1).mpr (.inr hz')⟩
  refine ⟨he, hv, ?_, hvw, Set.inter_subset_left, hμ, ?_⟩
  · by_cases hr : Reg
    · have hWU : W = U := Set.Subset.antisymm Set.inter_subset_left
        (fun z hz => ⟨hz, (h z hz).mpr (Or.inl hr)⟩)
      rw [hWU]
      exact hU
    · have hWV : W = V := by
        refine Set.Subset.antisymm ?_ hvw
        intro z hz
        have haxis := ((h z hz.1).mp hz.2).resolve_left hr
        refine ⟨hz.1, ?_⟩
        rw [he]
        exact haxis
      rw [hWV]
      exact hv
  · apply le_antisymm (Measure.restrict_mono (show W ⊆ U from Set.inter_subset_left) le_rfl)
    calc
      volume.restrict U = volume.restrict V := hμ.symm
      _ ≤ volume.restrict W := Measure.restrict_mono hvw le_rfl

private theorem projected_values
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := NativeP S
    let charts := fun s => S.atlas.charts s
    let X := fun a : P => extChartAt (𝓡 4) a
    let valid := fun i : P ⊕ Completion.Surface disk => Sum.elim (fun a : P => (X a).target)
      (fun s => ASDGeometry.uniformizingSource S.completion ν (charts s).chart) i
    let dom := fun i : P ⊕ Completion.Surface disk => Sum.elim (fun a : P => (X a).target)
      (fun s => ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart) i
    let proj := fun i : P ⊕ Completion.Surface disk =>
      Sum.elim (fun (a : P) (z : E4) => ((X a).symm z).val)
        (fun s => ASDGeometry.uniformizingMap S.completion ν (charts s).chart) i
    let above := fun (i : P ⊕ Completion.Surface disk) (z : E4) (q : P) =>
      Sum.elim (fun a : P => (X a).symm z = q)
        (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart,
          ASDAdjoint.coverPoint ν (charts s).chart ⟨z,hz⟩ = q) i
    ∀ (i : P ⊕ Completion.Surface disk) (q₀ : E4 → P),
      Sum.elim (fun a : P => q₀ = (X a).symm)
        (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart,
          q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) i →
      (∀ z ∈ dom i, above i z (q₀ z)) ∧
      ∀ z ∈ valid i, ∀ p : P, proj i z = p.val → z ∈ dom i ∧ q₀ z = p := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro P charts X valid dom proj above i q₀ hq
  cases i with
  | inl a =>
    change q₀ = (X a).symm at hq
    subst q₀
    refine ⟨fun _ _ => rfl, ?_⟩
    intro z hz p hp
    exact ⟨hz, Subtype.ext hp⟩
  | inr s =>
    change ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart,
      q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z at hq
    refine ⟨fun z hz => ⟨hz, (hq ⟨z,hz⟩).symm⟩, ?_⟩
    intro z hz p hp
    have hx : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart := by
      refine ⟨hz, ?_⟩
      change proj (.inr s) z ∉ Set.range (Completion.surfaceMap disk)
      rw [hp]
      exact p.property
    exact ⟨hx, (hq ⟨z,hx⟩).trans (Subtype.ext hp)⟩

/-- Work at the height of the actual center. Both the weak test and the
unitary reading use the original q and the same frame domain W₁. -/
theorem zero_shift_columns_on_the_actual_slab :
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
        (∀ p ∈ U, (θ p).1 = actualCompletedHeight disk p.val) ∧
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
        let σ := fun y : Y =>
          stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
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
        let P := NativeP S
        let valid := Sum.elim (fun a : P => (X a).target)
          (fun s => ASDGeometry.uniformizingSource S.completion ν (charts s).chart) i
        let proj := Sum.elim (fun (a : P) (z : E4) => ((X a).symm z).val)
          (fun s => ASDGeometry.uniformizingMap S.completion ν (charts s).chart) i
        let above := fun (z : E4) (q : P) => Sum.elim (fun a : P => (X a).symm z = q)
          (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart,
            ASDAdjoint.coverPoint ν (charts s).chart ⟨z,hz⟩ = q) i
        (∀ z ∈ T, α z ∈ valid) →
        (∀ z ∈ T, α z ∈ D ↔ (∃ a, i = .inl a) ∨ ASDGeometry.normalProjection z ≠ 0) →
        ∀ ℓ : ℕ,
          let a := (ℓ : ℝ) - 1
          let b := (ℓ : ℝ) + 2
          (∀ z ∈ T, ∀ p : P, above (α z) p → p ∈ U ∧ actualCompletedHeight disk p.val ∈ Ioo a b) →
          ∃ C : ℝ≥0∞, C ≠ (⊤ : ℝ≥0∞) ∧ ∃ r : ℝ, 0 < r ∧
            Metric.closedBall 0 r ⊆ T ∧
            α '' Metric.closedBall 0 r ⊆ Metric.ball c₀ (R / 2) ∧
            ∃ split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ),
              let Z := {z : E4 | (WithLp.ofLp (split z)).2 = 0}
              let U₁ := Metric.ball (0 : E4) r
              let V := U₁ \ Z
              let W₁ := U₁ ∩ α ⁻¹' D
              let W' := W ∩ (U ∩ θ ⁻¹' (Icc a b ×ˢ univ))
              let m₁ := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
              let Q := q ∘ α
              let Q₀ := q₀ ∘ α
              let d := fun y => (mfderiv I₀ (𝓡 4) q₀ y).comp
                (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
              let dQ₀ := fun z => (mfderiv I₀ (𝓡 4) Q₀ z).comp
                (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
              let π₀ := θ ∘ Q
              let χ := fun z => ((π₀ z).1, σ (π₀ z).2)
              Z = {z : E4 | ASDGeometry.normalProjection z = 0} ∧
              IsOpen V ∧ IsOpen W₁ ∧ V ⊆ W₁ ∧ W₁ ⊆ U₁ ∧
              volume.restrict V = volume.restrict U₁ ∧ volume.restrict W₁ = volume.restrict U₁ ∧
              α '' W₁ ⊆ D ∧
              (∀ z ∈ U₁, ∀ p : P, proj (α z) = p.val → z ∈ W₁ ∧ Q z = p ∧ Q₀ z = p) ∧
              Measure.QuasiMeasurePreserving Q (volume.restrict W₁) S.measure ∧
              Set.EqOn Q Q₀ W₁ ∧ MapsTo Q₀ W₁ U ∧
              (∀ z ∈ W₁, actualCompletedHeight disk (Q₀ z).val ∈ Ioo a b) ∧
              ∃ M : E4 → Matrix (Fin 4) (Fin 4) ℝ,
                (∀ k i, ContinuousOn (fun z => M z k i) W₁) ∧
                (∀ z ∈ W₁, ∀ j, ∑ k, (M z k j) ^ 2 ≤ (2 : ℝ) ^ 2) ∧
                (∀ z ∈ W₁, ∀ j,
                  dQ₀ z (eᵢ j) = t • ∑ k, P₀ k j • d (α z) (eᵢ k) ∧
                  dQ₀ z (eᵢ j) = ∑ k, M z k j • Fₖ (Q₀ z) k) ∧
                MeasurableSet W' ∧ W' ⊆ W ∧ InjOn θ W' ∧ MapsTo Q W₁ W' ∧
                Measurable π₀ ∧ ContinuousOn π₀ W₁ ∧ MapsTo π₀ W₁ (Ioo a b ×ˢ univ) ∧
                Measure.map π₀ (volume.restrict W₁) ≤ C • m₁ ∧
                Measure.map θ (S.measure.restrict W') = m₁.restrict (θ '' W') ∧
                ContDiffOn ℝ ∞ χ W₁ ∧
                (∀ x ∈ W₁, ∀ y ∈ W₁, χ x = χ y ↔ Q x = Q y) ∧
                (∀ z ∈ W₁, ∃ D' : E4 ≃L[ℝ] F, HasFDerivAt χ (D' : E4 →L[ℝ] F) z) ∧
                (∀ z ∈ W₁, (M z)ᵀ * M z = t ^ 2 • G z) ∧
                ∀ z ∈ W₁, ∀ J : E4 ≃L[ℝ] F,
                  let ψ := J.symm ∘ χ
                  ContDiffAt ℝ 1 ψ z ∧ (fderiv ℝ ψ z).IsInvertible ∧
                  fderiv ℝ ψ z = J.symm.toContinuousLinearMap.comp (fderiv ℝ χ z) ∧
                  ∀ i, fderiv ℝ ψ z (eᵢ i) = ∑ k, M z k i • J.symm (E k (π₀ z).2) := by
  intro K disk ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro hG hν e c hc j dEnd U
  obtain ⟨θ, hm, hθ, hU, hcont, hcharts⟩ :=
    one_inverse_read_fixes_the_four_columns_for_every_translation S hG hν e c hc
  have hheight : ∀ p ∈ U, (θ p).1 = actualCompletedHeight disk p.val := by
    intro p hp
    obtain ⟨y, hy⟩ := c.surjective ⟨p, hp⟩
    have hj : j y = p := congrArg Subtype.val hy
    have hval : (j y).val = canonicalEndPoint (disk := disk) e y := hc.1 y
    rw [← hj, hθ y, hval]
    exact (actualCompletedHeight_openEnd disk e
      (y.1.val, ⟨y.2.val, lt_trans (zero_lt_one : (0 : ℝ) < 1) y.2.property⟩)).symm
  obtain ⟨_, _, hmeasure⟩ :=
    the_metric_and_slab_measure_belong_to_every_actual_column_reading S hG hν e c hc θ hm hθ
  refine ⟨θ, hm, hθ, hU, hcont, hheight, ?_⟩
  intro i R charts X ctr c₀ Ω W D ρ haxis hR hρ hpos hW
    Y F I σ E χ₀ dχ Fₖ I₀ eᵢ x Fraw sgn g A D₀ hraw
    L Pscale t ht ht₁ hscale α P₀ G T hT hzero hId hsmooth hpd
    η q₀ q hread heq hq hqmap
    P valid proj above hvalid haxisDomain ℓ a b hband
  obtain ⟨_, _, r₁, hr₁, htR, haR, hpull⟩ :=
    hcharts i R haxis hR hρ hpos hW x Fraw sgn g A D₀ hraw
      L Pscale t ht ht₁ hscale T hT hzero hId hsmooth hpd q₀ q hread heq hq hqmap
  obtain ⟨C, hC, r₂, hr₂, _, _, hgeo⟩ :=
    hmeasure i R haxis hR hρ hpos hW x Fraw sgn g A D₀ hraw
      L Pscale t ht ht₁ hscale T hT hzero hId hsmooth hpd q₀ q hread heq hq hqmap
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hrT : Metric.closedBall (0 : E4) r ⊆ T :=
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans htR
  have hrα : α '' Metric.closedBall (0 : E4) r ⊆ Metric.ball c₀ (R / 2) :=
    (Set.image_mono (Metric.closedBall_subset_closedBall (min_le_left _ _))).trans haR
  let U₀ := Metric.ball (0 : E4) r
  have hut : U₀ ⊆ T := Metric.ball_subset_closedBall.trans hrT
  obtain ⟨split, hsplit, hv, hw, hvw, hwu, hμv, hμw⟩ :=
    regular_and_branched_domains U₀ D α (∃ a, i = .inl a) Metric.isOpen_ball
      (fun z hz => haxisDomain z (hut hz))
  refine ⟨C, hC, r, hr, hrT, hrα, split, ?_⟩
  intro Z U₁ V W₁ W' m₁ Q Q₀ d dQ₀ π₀ χ
  obtain ⟨hpoint, hlift⟩ := projected_values S i q₀ hread
  have hD : α '' W₁ ⊆ D := by
    rintro _ ⟨z,hz,rfl⟩
    exact hz.2
  have htime : ∀ z ∈ W₁, Q₀ z ∈ U ∧ actualCompletedHeight disk (Q₀ z).val ∈ Ioo a b :=
    fun z hz => hband z (hut (hwu hz)) (Q₀ z) (hpoint (α z) hz.2)
  have hQU : MapsTo Q W₁ U := by
    intro z hz
    have hgraph : Q z = Q₀ z := heq (show α z ∈ D from hz.2)
    rw [hgraph]
    exact (htime z hz).1
  have htime' : ∀ z ∈ W₁, (θ (Q z)).1 + 0 ∈ Ioo a b := by
    intro z hz
    rw [add_zero, hheight (Q z) (hQU hz)]
    have hgraph : Q z = Q₀ z := heq (show α z ∈ D from hz.2)
    rw [hgraph]
    exact (htime z hz).2
  let B := Y × ↥Completion.PositiveTime
  let jEnd := actualEndMap S.completion e
  have hid : ContMDiffOn (𝓡 4) (𝓡 4) ∞ (id : P → P) U := contMDiff_id.contMDiffOn
  have hshift : ∀ (p : B) (hp : 1 < p.2.val),
      id (jEnd p) = jEnd (p.1, ⟨p.2.val + 0, by
        change 0 < p.2.val + 0
        exact add_pos_of_pos_of_nonneg (lt_trans zero_lt_one hp) le_rfl⟩) := by
    intro p _
    exact congrArg jEnd (Prod.ext rfl (Subtype.ext (add_zero _).symm))
  have hw₁ : W₁ ⊆ Metric.ball 0 r₁ := hwu.trans (Metric.ball_subset_ball (min_le_left _ _))
  have hw₂ : W₁ ⊆ Metric.ball 0 r₂ := hwu.trans (Metric.ball_subset_ball (min_le_right _ _))
  obtain ⟨hqm, hqq, hqu, M, hM, hnorm, hcols, hπ⟩ :=
    hpull (fun _ => 0) (fun _ => a) (fun _ => b) W₁ (fun _ => id)
      hw hw₁ hD hQU (fun _ => le_rfl) (fun _ => hid) (fun _ => hshift) (fun _ => htime')
  have hj : ∀ z ∈ W₁, ∀ J : E4 ≃L[ℝ] F,
      let ψ := J.symm ∘ χ
      ContDiffAt ℝ 1 ψ z ∧ (fderiv ℝ ψ z).IsInvertible ∧
      fderiv ℝ ψ z = J.symm.toContinuousLinearMap.comp (fderiv ℝ χ z) ∧
      ∀ i, fderiv ℝ ψ z (eᵢ i) = ∑ k, M z k i • J.symm (E k (π₀ z).2) := by
    intro z hz
    have hJ := ((hπ 0).2.2.2 z hz).2.2.2.1
    simp only [Function.comp_def, add_zero] at hJ
    exact hJ
  have hgeom := hgeo 0 a b W₁ le_rfl id hid hshift hw hw₂ hD hQU htime'
  simp only [Function.comp_def, add_zero, Prod.mk.eta] at hgeom
  obtain ⟨_, _, hmW, hWsub, _, hinj, hmap, hpm, hpc, hpt, hbound, hmeas, hχ,
    hfib, hder, hmetric⟩ := hgeom
  refine ⟨hsplit, hv, hw, hvw, hwu, hμv, hμw, hD, ?_, hqm, hqq, hqu,
    (fun z hz => (htime z hz).2), M, hM, hnorm, hcols, hmW, hWsub, hinj, hmap,
    hpm, hpc, hpt, hbound, hmeas, hχ, hfib, hder, ?_, hj⟩
  · intro z hz p hp
    obtain ⟨hd, hé⟩ := hlift (α z) (hvalid z (hut hz)) p hp
    exact ⟨⟨hz, hd⟩, (heq hd).trans hé, hé⟩
  · exact hmetric M (fun z hz J => (hj z hz J).2.2.2)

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
        (∀ p ∈ U, (θ p).1 = actualCompletedHeight disk p.val) ∧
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
        let σ := fun y : Y =>
          stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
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
        let P := NativeP S
        let valid := Sum.elim (fun a : P => (X a).target)
          (fun s => ASDGeometry.uniformizingSource S.completion ν (charts s).chart) i
        let proj := Sum.elim (fun (a : P) (z : E4) => ((X a).symm z).val)
          (fun s => ASDGeometry.uniformizingMap S.completion ν (charts s).chart) i
        let above := fun (z : E4) (q : P) => Sum.elim (fun a : P => (X a).symm z = q)
          (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart,
            ASDAdjoint.coverPoint ν (charts s).chart ⟨z,hz⟩ = q) i
        (∀ z ∈ T, α z ∈ valid) →
        (∀ z ∈ T, α z ∈ D ↔ (∃ a, i = .inl a) ∨ ASDGeometry.normalProjection z ≠ 0) →
        ∀ ℓ : ℕ,
          let a := (ℓ : ℝ) - 1
          let b := (ℓ : ℝ) + 2
          (∀ z ∈ T, ∀ p : P, above (α z) p → p ∈ U ∧ actualCompletedHeight disk p.val ∈ Ioo a b) →
          ∃ C : ℝ≥0∞, C ≠ (⊤ : ℝ≥0∞) ∧ ∃ r : ℝ, 0 < r ∧
            Metric.closedBall 0 r ⊆ T ∧
            α '' Metric.closedBall 0 r ⊆ Metric.ball c₀ (R / 2) ∧
            ∃ split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ),
              let Z := {z : E4 | (WithLp.ofLp (split z)).2 = 0}
              let U₁ := Metric.ball (0 : E4) r
              let V := U₁ \ Z
              let W₁ := U₁ ∩ α ⁻¹' D
              let W' := W ∩ (U ∩ θ ⁻¹' (Icc a b ×ˢ univ))
              let m₁ := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
              let Q := q ∘ α
              let Q₀ := q₀ ∘ α
              let d := fun y => (mfderiv I₀ (𝓡 4) q₀ y).comp
                (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
              let dQ₀ := fun z => (mfderiv I₀ (𝓡 4) Q₀ z).comp
                (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
              let π₀ := θ ∘ Q
              let χ := fun z => ((π₀ z).1, σ (π₀ z).2)
              Z = {z : E4 | ASDGeometry.normalProjection z = 0} ∧
              IsOpen V ∧ IsOpen W₁ ∧ V ⊆ W₁ ∧ W₁ ⊆ U₁ ∧
              volume.restrict V = volume.restrict U₁ ∧ volume.restrict W₁ = volume.restrict U₁ ∧
              α '' W₁ ⊆ D ∧
              (∀ z ∈ U₁, ∀ p : P, proj (α z) = p.val → z ∈ W₁ ∧ Q z = p ∧ Q₀ z = p) ∧
              Measure.QuasiMeasurePreserving Q (volume.restrict W₁) S.measure ∧
              Set.EqOn Q Q₀ W₁ ∧ MapsTo Q₀ W₁ U ∧
              (∀ z ∈ W₁, actualCompletedHeight disk (Q₀ z).val ∈ Ioo a b) ∧
              ∃ M : E4 → Matrix (Fin 4) (Fin 4) ℝ,
                (∀ k i, ContinuousOn (fun z => M z k i) W₁) ∧
                (∀ z ∈ W₁, ∀ j, ∑ k, (M z k j) ^ 2 ≤ (2 : ℝ) ^ 2) ∧
                (∀ z ∈ W₁, ∀ j,
                  dQ₀ z (eᵢ j) = t • ∑ k, P₀ k j • d (α z) (eᵢ k) ∧
                  dQ₀ z (eᵢ j) = ∑ k, M z k j • Fₖ (Q₀ z) k) ∧
                MeasurableSet W' ∧ W' ⊆ W ∧ InjOn θ W' ∧ MapsTo Q W₁ W' ∧
                Measurable π₀ ∧ ContinuousOn π₀ W₁ ∧ MapsTo π₀ W₁ (Ioo a b ×ˢ univ) ∧
                Measure.map π₀ (volume.restrict W₁) ≤ C • m₁ ∧
                Measure.map θ (S.measure.restrict W') = m₁.restrict (θ '' W') ∧
                ContDiffOn ℝ ∞ χ W₁ ∧
                (∀ x ∈ W₁, ∀ y ∈ W₁, χ x = χ y ↔ Q x = Q y) ∧
                (∀ z ∈ W₁, ∃ D' : E4 ≃L[ℝ] F, HasFDerivAt χ (D' : E4 →L[ℝ] F) z) ∧
                (∀ z ∈ W₁, (M z)ᵀ * M z = t ^ 2 • G z) ∧
                ∀ z ∈ W₁, ∀ J : E4 ≃L[ℝ] F,
                  let ψ := J.symm ∘ χ
                  ContDiffAt ℝ 1 ψ z ∧ (fderiv ℝ ψ z).IsInvertible ∧
                  fderiv ℝ ψ z = J.symm.toContinuousLinearMap.comp (fderiv ℝ χ z) ∧
                  ∀ i, fderiv ℝ ψ z (eᵢ i) = ∑ k, M z k i • J.symm (E k (π₀ z).2) := zero_shift_columns_on_the_actual_slab.{u}

end KnotHolonomy.ProofExecution20261113.OriginalZeroShiftColumnsOnTheActualSlab
