import KnotHolonomy.ProofExecution20261113.OriginalTheUncutPhysicalChartAndItsInverseShareEveryShiftedDirection
import KnotHolonomy.ProofExecution20261113.OriginalOneNativeChartBoundWorksForEveryShiftedPhysicalTestWindow

noncomputable section

open Set Filter Function Bundle Manifold
open scoped _root_.Topology ContDiff Manifold EuclideanSpace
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
open OriginalTheSameUncutClockGivesTheActualSmoothInverseOnBothEnds
open OriginalTheVerySameInverseCylinderChartCarriesTheFourEndDirections

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 16000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 950000
set_option linter.style.haveILetI false

open MeasureTheory ASDSectors
open scoped BigOperators ENNReal Pointwise
open OriginalEveryUncutEndWindowHasTheSamePhysicalProductMeasure
open OriginalTheSamePhysicalWindowHasEveryShiftedSlabRead
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalOneSmallPhysicalWindowHasTheSameAffineDensityBound
open OriginalOneNativeChartBoundWorksForEveryShiftedPhysicalTestWindow
open OriginalTheUncutPhysicalChartAndItsInverseShareEveryShiftedDirection

local notation "E4" => AffineSpace4

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalClockGivesBothTheMeasureBoundAndTheActualInverse

universe u

theorem one_physical_clock_gives_both_the_measure_bound_and_the_actual_inverse :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    S.GeometryConditions → 0 < (ν : ℝ) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
      let j := fun x : NativeEndCylinder K e => (c x).val
      let d := endTimeProduct K e
      let U := nativeEndRegion S.completion e
      ∃ θ : NativeP S → ℝ × EndBase K e,
        Measurable θ ∧ (∀ x, θ (j x) = d x) ∧
        (∀ (c₀ : E4) (R : ℝ) (ρ : E4 → ℝ) (b₀ : E4) (L : E4 ≃L[ℝ] E4),
          0 < R →
          ContinuousOn ρ (Metric.closedBall c₀ (R / 2)) →
          (∀ x ∈ Metric.closedBall c₀ (R / 2), 0 < ρ x) →
          let α := actualAffineCoordinateEquiv b₀ L
          let Ω := Metric.ball c₀ R
          let η := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (ρ x))
          ∀ (q : E4 → NativeP S) (W : Set (NativeP S)),
            Measurable q → η.map q = S.measure.restrict W →
            MeasurableSet W → MeasurableSet U →
            ∃ C : ℝ≥0∞, C ≠ (⊤ : ℝ≥0∞) ∧ ∀ (s a b : ℝ) (V : Set E4),
              let τ := fun p : ℝ × EndBase K e => (p.1 + s, p.2)
              let ξ := τ ∘ θ
              let slabMeasure := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
              let W' := W ∩ (U ∩ ξ ⁻¹' (Icc a b ×ˢ univ))
              let chartMap := ξ ∘ q ∘ α
              α '' V ⊆ Metric.ball c₀ (R / 2) →
              MapsTo (q ∘ α) V W' →
              Measurable chartMap ∧ Measure.map chartMap (volume.restrict V) ≤ C • slabMeasure ∧
                Measure.map ξ (S.measure.restrict W') = slabMeasure.restrict (ξ '' W')) ∧
        let G := S.completion
        letI := G.ambientCharts
        letI := G.ambientManifold
        let Y := EndBase K e
        let T := ↥Completion.PositiveTime
        let F := ℝ × Model 3
        let I := 𝓘(ℝ, F)
        let B := Y × T
        let σ := fun y : Y =>
          stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
        let Λ := fun p : B => (p.2.val, σ p.1)
        let D := Ioi (1 : ℝ) ×ˢ range σ
        let j := actualEndMap G e
        let E : Fin 4 → Y → F :=
          Fin.cons (fun _ => (1, 0)) (fun k y =>
            (0, mfderiv (𝓡 3) (𝓡 3) σ y
              (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
        let U := nativeEndRegion G e
        let χ := fun q : NativeP S => ((θ q).1, σ (θ q).2)
        Injective σ ∧ IsOpen D ∧ IsOpen U ∧
        (∀ i, Continuous (E i)) ∧
        (∀ i y, (E i y).1 = if i = 0 then 1 else 0) ∧
        ∃ τ : Model 3 → Y,
          LeftInverse τ σ ∧
          let κ := fun z : F =>
            (τ z.2, (⟨max 1 z.1, by
              change 0 < max (1 : ℝ) z.1
              exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩ : T))
          let Φ := j ∘ κ
          ContMDiffOn I (𝓡 4) ∞ Φ D ∧
          ContMDiffOn (𝓡 4) I ∞ χ U ∧
          (∀ z ∈ D, Φ z ∈ U ∧ χ (Φ z) = z) ∧
          (∀ q ∈ U, χ q ∈ D ∧ Φ (χ q) = q ∧
            (mfderiv (𝓡 4) I χ q).IsInvertible ∧
            (mfderiv (𝓡 4) I χ q).inverse = mfderiv I (𝓡 4) Φ (χ q)) ∧
          (∀ p : B, 1 < p.2.val →
            Φ (Λ p) = j p ∧ j p ∈ U ∧ χ (j p) = Λ p ∧
            ∀ i, mfderiv I (𝓡 4) Φ (Λ p) (E i p.1) =
              actualEndMetricFrame S e (p.1.val, p.2)
                (actual_boundary_cylinder_is_off_surface G e p) 1 i) ∧
          ∀ s : ℝ,
            let χs := fun q : NativeP S => ((θ q).1 + s, σ (θ q).2)
            InjOn χs U ∧ ContMDiffOn (𝓡 4) I ∞ χs U ∧
            ∀ q ∈ U, mfderiv (𝓡 4) I χs q = mfderiv (𝓡 4) I χ q := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hG hν e c hc j d U
  obtain ⟨θ, hm, hθ, hbound⟩ :=
    one_native_chart_bound_works_for_every_shifted_physical_test_window S hG e c hc
  exact ⟨θ, hm, hθ, hbound,
    the_uncut_physical_chart_and_its_inverse_share_every_shifted_direction S hν e c hc θ hθ⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    S.GeometryConditions → 0 < (ν : ℝ) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
      let j := fun x : NativeEndCylinder K e => (c x).val
      let d := endTimeProduct K e
      let U := nativeEndRegion S.completion e
      ∃ θ : NativeP S → ℝ × EndBase K e,
        Measurable θ ∧ (∀ x, θ (j x) = d x) ∧
        (∀ (c₀ : E4) (R : ℝ) (ρ : E4 → ℝ) (b₀ : E4) (L : E4 ≃L[ℝ] E4),
          0 < R →
          ContinuousOn ρ (Metric.closedBall c₀ (R / 2)) →
          (∀ x ∈ Metric.closedBall c₀ (R / 2), 0 < ρ x) →
          let α := actualAffineCoordinateEquiv b₀ L
          let Ω := Metric.ball c₀ R
          let η := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (ρ x))
          ∀ (q : E4 → NativeP S) (W : Set (NativeP S)),
            Measurable q → η.map q = S.measure.restrict W →
            MeasurableSet W → MeasurableSet U →
            ∃ C : ℝ≥0∞, C ≠ (⊤ : ℝ≥0∞) ∧ ∀ (s a b : ℝ) (V : Set E4),
              let τ := fun p : ℝ × EndBase K e => (p.1 + s, p.2)
              let ξ := τ ∘ θ
              let slabMeasure := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
              let W' := W ∩ (U ∩ ξ ⁻¹' (Icc a b ×ˢ univ))
              let chartMap := ξ ∘ q ∘ α
              α '' V ⊆ Metric.ball c₀ (R / 2) →
              MapsTo (q ∘ α) V W' →
              Measurable chartMap ∧ Measure.map chartMap (volume.restrict V) ≤ C • slabMeasure ∧
                Measure.map ξ (S.measure.restrict W') = slabMeasure.restrict (ξ '' W')) ∧
        let G := S.completion
        letI := G.ambientCharts
        letI := G.ambientManifold
        let Y := EndBase K e
        let T := ↥Completion.PositiveTime
        let F := ℝ × Model 3
        let I := 𝓘(ℝ, F)
        let B := Y × T
        let σ := fun y : Y =>
          stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
        let Λ := fun p : B => (p.2.val, σ p.1)
        let D := Ioi (1 : ℝ) ×ˢ range σ
        let j := actualEndMap G e
        let E : Fin 4 → Y → F :=
          Fin.cons (fun _ => (1, 0)) (fun k y =>
            (0, mfderiv (𝓡 3) (𝓡 3) σ y
              (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
        let U := nativeEndRegion G e
        let χ := fun q : NativeP S => ((θ q).1, σ (θ q).2)
        Injective σ ∧ IsOpen D ∧ IsOpen U ∧
        (∀ i, Continuous (E i)) ∧
        (∀ i y, (E i y).1 = if i = 0 then 1 else 0) ∧
        ∃ τ : Model 3 → Y,
          LeftInverse τ σ ∧
          let κ := fun z : F =>
            (τ z.2, (⟨max 1 z.1, by
              change 0 < max (1 : ℝ) z.1
              exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩ : T))
          let Φ := j ∘ κ
          ContMDiffOn I (𝓡 4) ∞ Φ D ∧
          ContMDiffOn (𝓡 4) I ∞ χ U ∧
          (∀ z ∈ D, Φ z ∈ U ∧ χ (Φ z) = z) ∧
          (∀ q ∈ U, χ q ∈ D ∧ Φ (χ q) = q ∧
            (mfderiv (𝓡 4) I χ q).IsInvertible ∧
            (mfderiv (𝓡 4) I χ q).inverse = mfderiv I (𝓡 4) Φ (χ q)) ∧
          (∀ p : B, 1 < p.2.val →
            Φ (Λ p) = j p ∧ j p ∈ U ∧ χ (j p) = Λ p ∧
            ∀ i, mfderiv I (𝓡 4) Φ (Λ p) (E i p.1) =
              actualEndMetricFrame S e (p.1.val, p.2)
                (actual_boundary_cylinder_is_off_surface G e p) 1 i) ∧
          ∀ s : ℝ,
            let χs := fun q : NativeP S => ((θ q).1 + s, σ (θ q).2)
            InjOn χs U ∧ ContMDiffOn (𝓡 4) I ∞ χs U ∧
            ∀ q ∈ U, mfderiv (𝓡 4) I χs q = mfderiv (𝓡 4) I χ q := one_physical_clock_gives_both_the_measure_bound_and_the_actual_inverse.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalClockGivesBothTheMeasureBoundAndTheActualInverse
