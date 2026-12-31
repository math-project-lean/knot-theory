import KnotHolonomy.ProofExecution20261113.OriginalOneSmallPhysicalWindowHasTheSameAffineDensityBound
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalWindowHasEveryShiftedSlabRead

noncomputable section

open Set Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalEveryUncutEndWindowHasTheSamePhysicalProductMeasure
open OriginalTheSamePhysicalWindowHasEveryShiftedSlabRead
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalOneSmallPhysicalWindowHasTheSameAffineDensityBound
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise

set_option autoImplicit false
set_option Elab.async false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

local notation "E4" => AffineSpace4

namespace KnotHolonomy.ProofExecution20261113.OriginalOneNativeChartBoundWorksForEveryShiftedPhysicalTestWindow

universe u

/-- Concentrate the estimate before changing coordinates on the end.
The preimage of the cut is measurable even when the test set is arbitrary. -/
private theorem localize_pushed_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} {C : ℝ≥0∞}
    {V : Set X} {W D : Set Y}
    (hf : Measurable f) (hD : MeasurableSet D) (hsub : D ⊆ W)
    (hV : MapsTo f V D)
    (h : Measure.map f (μ.restrict V) ≤ C • ν.restrict W) :
    Measure.map f (μ.restrict V) ≤ C • ν.restrict D := by
  have hpre : V ⊆ f ⁻¹' D := hV
  have hkeep : (μ.restrict V).restrict (f ⁻¹' D) = μ.restrict V := by
    rw [Measure.restrict_restrict (hf hD), inter_eq_right.mpr hpre]
  have hr := Measure.restrict_mono_measure h D
  rw [Measure.restrict_map hf hD, hkeep, Measure.restrict_smul,
    Measure.restrict_restrict_of_subset hsub] at hr
  exact hr

private theorem push_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ η : Measure X} {C : ℝ≥0∞} {f : X → Y}
    (hf : Measurable f) (h : μ ≤ C • η) :
    μ.map f ≤ C • η.map f := by
  have hmap := Measure.map_mono h hf
  rw [Measure.map_smul C hf.aemeasurable] at hmap
  exact hmap

/-- Choose the native read once, then choose the affine constant before the
translation, slab endpoints and test set. Only the cut must lie in the end. -/
theorem one_native_chart_bound_works_for_every_shifted_physical_test_window :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    S.GeometryConditions →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
      let j := fun x : NativeEndCylinder K e => (c x).val
      let d := endTimeProduct K e
      let U := nativeEndRegion S.completion e
      ∃ θ : NativeP S → ℝ × EndBase K e,
        Measurable θ ∧ (∀ x, θ (j x) = d x) ∧
        ∀ (c₀ : E4) (R : ℝ) (ρ : E4 → ℝ) (b₀ : E4) (L : E4 ≃L[ℝ] E4),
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
                Measure.map ξ (S.measure.restrict W') = slabMeasure.restrict (ξ '' W') := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hG e c hc j d U
  obtain ⟨θ, hm, hread, hslab⟩ :=
    the_same_physical_window_has_every_shifted_slab_read S hG e c hc
  refine ⟨θ, hm, hread, ?_⟩
  intro c₀ R ρ b₀ L hR hd hp α Ω η q W hq hη hW hU
  obtain ⟨C, hC, hbound⟩ :=
    one_small_physical_window_has_the_same_affine_density_bound c₀ R ρ b₀ L hR hd hp
  refine ⟨C, hC, ?_⟩
  intro s a b V τ ξ slabMeasure W' chartMap hV hmaps
  have hτ : Measurable τ :=
    ((MeasurableEquiv.addRight s).prodCongr (MeasurableEquiv.refl (EndBase K e))).measurable
  have hξ : Measurable ξ := hτ.comp hm
  have hα : Measurable α := α.continuous.measurable
  have hf : Measurable (q ∘ α) := hq.comp hα
  have hcut : MeasurableSet W' :=
    hW.inter (hU.inter (hξ (measurableSet_Icc.prod MeasurableSet.univ)))
  have hsub : W' ⊆ U := fun _ hx => hx.2.1
  have him : ξ '' W' ⊆ Icc a b ×ˢ univ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2.2
  obtain ⟨heq, hle⟩ := hslab W' hsub s a b him
  refine ⟨hξ.comp hf, ?_, heq⟩
  have hbig : Measure.map (q ∘ α) (volume.restrict V) ≤ C • S.measure.restrict W := by
    rw [← Measure.map_map hq hα, ← hη]
    exact push_bound hq (hbound V hV)
  have hsmall := localize_pushed_bound hf hcut (show W' ⊆ W from inter_subset_left) hmaps hbig
  calc
    Measure.map chartMap (volume.restrict V) =
        Measure.map ξ (Measure.map (q ∘ α) (volume.restrict V)) := (Measure.map_map hξ hf).symm
    _ ≤ C • Measure.map ξ (S.measure.restrict W') := push_bound hξ hsmall
    _ ≤ C • slabMeasure := by gcongr

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    S.GeometryConditions →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
      let j := fun x : NativeEndCylinder K e => (c x).val
      let d := endTimeProduct K e
      let U := nativeEndRegion S.completion e
      ∃ θ : NativeP S → ℝ × EndBase K e,
        Measurable θ ∧ (∀ x, θ (j x) = d x) ∧
        ∀ (c₀ : E4) (R : ℝ) (ρ : E4 → ℝ) (b₀ : E4) (L : E4 ≃L[ℝ] E4),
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
                Measure.map ξ (S.measure.restrict W') = slabMeasure.restrict (ξ '' W') := one_native_chart_bound_works_for_every_shifted_physical_test_window.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneNativeChartBoundWorksForEveryShiftedPhysicalTestWindow
