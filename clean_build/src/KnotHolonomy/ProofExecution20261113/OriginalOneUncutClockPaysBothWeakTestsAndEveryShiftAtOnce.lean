import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalClockGivesBothTheMeasureBoundAndTheActualInverse
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalPredicateHoldsInBothActualAffineReadsAfterTranslation

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold ENNReal Classical
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 24000
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 950000
set_option linter.style.haveILetI false

local notation "E4" => AffineSpace4
open OriginalOnePhysicalClockGivesBothTheMeasureBoundAndTheActualInverse
open OriginalTheSamePhysicalPredicateHoldsInBothActualAffineReadsAfterTranslation

namespace KnotHolonomy.ProofExecution20261113.OriginalOneUncutClockPaysBothWeakTestsAndEveryShiftAtOnce

universe u

/-- Only the restriction to the open end is prescribed.  Its inverse
description identifies the clock even at points outside all test windows. -/
private theorem clock_on_end
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool)
    (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e))
    (θ : NativeP S → ℝ × EndBase K e)
    (hθ : ∀ x, θ (c x).val = endTimeProduct K e x) :
    let U := nativeEndRegion S.completion e
    ContinuousOn θ U ∧ InjOn θ U := by
  intro U
  have hread : U.domRestrict θ = endTimeProduct K e ∘ c.symm := by
    funext p
    change θ p.val = endTimeProduct K e (c.symm p)
    have he := hθ (c.symm p)
    rw [c.apply_symm_apply] at he
    exact he
  have htime : Continuous (endTimeProduct K e) := by
    change Continuous (fun x : NativeEndCylinder K e => (x.2.val, x.1))
    exact (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst
  have hleft : LeftInverse (endTimeCylinder K e) (endTimeProduct K e) :=
    fun x => endTimeCylinder_endTimeProduct x
  constructor
  · apply continuousOn_iff_continuous_domRestrict.mpr
    rw [hread]
    exact htime.comp c.symm.continuous
  · have hi : Injective (U.domRestrict θ) := by
      rw [hread]
      exact hleft.injective.comp c.symm.injective
    intro p hp q hq heq
    have hsub : (⟨p, hp⟩ : U) = ⟨q, hq⟩ := @hi ⟨p, hp⟩ ⟨q, hq⟩ heq
    exact congrArg Subtype.val hsub

/-- The time translation is measurable on the entire product, while the
injectivity and continuity of the composite are needed only on the end. -/
private theorem shifted_clock
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool) :
    letI : MeasurableSpace (NativeP S) := borel _
    let U := nativeEndRegion S.completion e
    ∀ θ : NativeP S → ℝ × EndBase K e,
      Measurable θ → ContinuousOn θ U → InjOn θ U →
      ∀ s : ℝ,
        let τ := fun p : ℝ × EndBase K e => (p.1 + s, p.2)
        let ξ := τ ∘ θ
        Measurable ξ ∧ ContinuousOn ξ U ∧ InjOn ξ U := by
  letI : MeasurableSpace (NativeP S) := borel _
  intro U θ hm hc hi s τ ξ
  have ht : Continuous τ :=
    (continuous_fst.add continuous_const).prodMk continuous_snd
  have hmτ : Measurable τ :=
    (measurable_fst.add measurable_const).prodMk measurable_snd
  have hiτ : Injective τ := by
    intro p q heq
    have hfst : p.1 + s = q.1 + s := congrArg Prod.fst heq
    have hsnd := congrArg Prod.snd heq
    exact Prod.ext (add_right_cancel hfst) hsnd
  refine ⟨hmτ.comp hm, ht.comp_continuousOn hc, ?_⟩
  intro p hp q hq heq
  exact hi hp hq (hiτ heq)

/-- Open time bounds on the affine read place its image in the closed
physical window.  No measurability assumption on the affine test set is
used in the restriction. -/
private theorem physical_window
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool) :
    letI : MeasurableSpace (NativeP S) := borel _
    let U := nativeEndRegion S.completion e
    ∀ (W : Set (NativeP S)) (ξ : NativeP S → ℝ × EndBase K e),
      MeasurableSet W → MeasurableSet U →
      Measurable ξ → ContinuousOn ξ U → InjOn ξ U →
      ∀ (a b : ℝ) (V : Set E4) (Q : E4 → NativeP S),
        let W' := W ∩ (U ∩ ξ ⁻¹' (Icc a b ×ˢ univ))
        let endRead := ξ ∘ Q
        MapsTo Q V W → MapsTo Q V U → ContinuousOn Q V →
        (∀ x ∈ V, (endRead x).1 ∈ Ioo a b) →
        MeasurableSet W' ∧ W' ⊆ W ∧ InjOn ξ W' ∧
        MapsTo Q V W' ∧ ContinuousOn endRead V ∧ MapsTo endRead V (Ioo a b ×ˢ univ) := by
  letI : MeasurableSpace (NativeP S) := borel _
  intro U W ξ hW hU hm hc hi a b V Q W' endRead hQW hQU hQ ht
  have hbox : MeasurableSet (Icc a b ×ˢ (univ : Set (EndBase K e))) :=
    measurableSet_Icc.prod MeasurableSet.univ
  have hmeas : MeasurableSet W' := hW.inter (hU.inter (hm hbox))
  have hsubW : W' ⊆ W := fun _ hx => hx.1
  have hsubU : W' ⊆ U := fun _ hx => hx.2.1
  have hopen : MapsTo endRead V (Ioo a b ×ˢ univ) := by
    intro x hx
    exact ⟨ht x hx, mem_univ _⟩
  have hclosed : MapsTo endRead V (Icc a b ×ˢ univ) := by
    intro x hx
    have h := hopen hx
    exact ⟨⟨h.1.1.le, h.1.2.le⟩, h.2⟩
  have hmap : MapsTo Q V W' := by
    intro x hx
    exact ⟨hQW hx, hQU hx, hclosed hx⟩
  exact ⟨hmeas, hsubW, hi.mono hsubU, hmap, hc.comp hQ hQU, hopen⟩

theorem one_uncut_clock_pays_both_weak_tests_and_every_shift_at_once :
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
        IsOpen U ∧ ContinuousOn θ U ∧
        ∀ (c₀ : E4) (R : ℝ) (ρ : E4 → ℝ) (b₀ : E4) (L : E4 ≃L[ℝ] E4),
          0 < R →
          ContinuousOn ρ (Metric.closedBall c₀ (R / 2)) →
          (∀ x ∈ Metric.closedBall c₀ (R / 2), 0 < ρ x) →
          let α := actualAffineCoordinateEquiv b₀ L
          let Ω := Metric.ball c₀ R
          let η := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (ρ x))
          ∀ (q : E4 → NativeP S) (W : Set (NativeP S)),
            Measurable q → η.map q = S.measure.restrict W →
            MeasurableSet W →
            ∃ C : ℝ≥0∞, C ≠ (⊤ : ℝ≥0∞) ∧ ∀ (s a b : ℝ) (V : Set E4),
              let τ := fun p : ℝ × EndBase K e => (p.1 + s, p.2)
              let ξ := τ ∘ θ
              let slabMeasure := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
              let W' := W ∩ (U ∩ ξ ⁻¹' (Icc a b ×ˢ univ))
              let Q := q ∘ α
              let endRead := ξ ∘ Q
              α '' V ⊆ Metric.ball c₀ (R / 2) →
              MapsTo Q V W → MapsTo Q V U → ContinuousOn Q V →
              (∀ x ∈ V, (endRead x).1 ∈ Ioo a b) →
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
                    (Q z ∈ D → f (Q z) ∈ U → R (f (Q z))) := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hG hν e c hc j d U
  obtain ⟨θ, hm, hθ, hbound, hgeometry⟩ :=
    one_physical_clock_gives_both_the_measure_bound_and_the_actual_inverse
      S hG hν e c hc
  have hU : IsOpen U := hgeometry.2.2.1
  letI : BorelSpace (NativeP S) := ⟨rfl⟩
  have hUm : MeasurableSet U := hU.measurableSet
  obtain ⟨hcont, hinj⟩ := clock_on_end S e c θ hθ
  refine ⟨θ, hm, hθ, hU, hcont, ?_⟩
  intro c₀ R ρ b₀ L hR hρ hpos α Ω η q W hq hqmap hW
  obtain ⟨C, hC, hslabs⟩ :=
    hbound c₀ R ρ b₀ L hR hρ hpos q W hq hqmap hW hUm
  have htests :=
    the_same_physical_predicate_holds_in_both_actual_affine_reads_after_translation
      S hG c₀ R ρ b₀ L hR hρ hpos q W hq hqmap
  refine ⟨C, hC, ?_⟩
  intro s a b V τ ξ slabMeasure W' Q endRead hball hQW hQU hQ ht
  obtain ⟨hmξ, hcξ, hiξ⟩ :=
    shifted_clock S e θ hm hcont hinj s
  obtain ⟨hW', hsub, hi, hmap, hcendRead, hendRead⟩ :=
    physical_window S e W ξ hW hUm hmξ hcξ hiξ a b V Q hQW hQU hQ ht
  obtain ⟨hmendRead, hle, heq⟩ := hslabs s a b V hball hmap
  exact ⟨hW', hsub, hmξ, hi, hmap, hmendRead, hcendRead, hendRead, hle, heq, htests V hball⟩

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
        IsOpen U ∧ ContinuousOn θ U ∧
        ∀ (c₀ : E4) (R : ℝ) (ρ : E4 → ℝ) (b₀ : E4) (L : E4 ≃L[ℝ] E4),
          0 < R →
          ContinuousOn ρ (Metric.closedBall c₀ (R / 2)) →
          (∀ x ∈ Metric.closedBall c₀ (R / 2), 0 < ρ x) →
          let α := actualAffineCoordinateEquiv b₀ L
          let Ω := Metric.ball c₀ R
          let η := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (ρ x))
          ∀ (q : E4 → NativeP S) (W : Set (NativeP S)),
            Measurable q → η.map q = S.measure.restrict W →
            MeasurableSet W →
            ∃ C : ℝ≥0∞, C ≠ (⊤ : ℝ≥0∞) ∧ ∀ (s a b : ℝ) (V : Set E4),
              let τ := fun p : ℝ × EndBase K e => (p.1 + s, p.2)
              let ξ := τ ∘ θ
              let slabMeasure := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
              let W' := W ∩ (U ∩ ξ ⁻¹' (Icc a b ×ˢ univ))
              let Q := q ∘ α
              let endRead := ξ ∘ Q
              α '' V ⊆ Metric.ball c₀ (R / 2) →
              MapsTo Q V W → MapsTo Q V U → ContinuousOn Q V →
              (∀ x ∈ V, (endRead x).1 ∈ Ioo a b) →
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
                    (Q z ∈ D → f (Q z) ∈ U → R (f (Q z))) := one_uncut_clock_pays_both_weak_tests_and_every_shift_at_once.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneUncutClockPaysBothWeakTestsAndEveryShiftAtOnce
