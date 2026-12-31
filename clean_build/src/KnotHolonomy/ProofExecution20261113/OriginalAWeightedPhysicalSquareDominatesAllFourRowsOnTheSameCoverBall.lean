import KnotHolonomy.ProofExecution20261113.OriginalTheSameRegularDensityReturnsBothIntegrablePhysicalMoments

noncomputable section

open Set Filter Function MeasureTheory
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open private remove_density_from_square from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameRegularDensityReturnsBothIntegrablePhysicalMoments

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 350000

namespace KnotHolonomy.ProofExecution20261113.OriginalAWeightedPhysicalSquareDominatesAllFourRowsOnTheSameCoverBall

universe u

/-- Bound the density below on the open ball. Using the absolute radius
for the compact comparison set also handles empty balls. -/
private theorem lower_bound_on_ball (x : Model 4) (r : ℝ)
    (ρ : Model 4 → ℝ) (hc : Continuous ρ) (hp : ∀ z, 0 < ρ z) :
    ∃ b : ℝ, 0 < b ∧ ∀ z ∈ Metric.ball x r, b ≤ ρ z := by
  have hne : (Metric.closedBall x |r|).Nonempty :=
    ⟨x, Metric.mem_closedBall_self (abs_nonneg r)⟩
  obtain ⟨y, _, hmin⟩ :=
    (isCompact_closedBall x |r|).exists_isMinOn hne hc.continuousOn
  refine ⟨ρ y, hp y, ?_⟩
  intro z hz
  exact hmin (Metric.mem_closedBall.mpr
    ((Metric.mem_ball.mp hz).le.trans (le_abs_self r)))

/-- The maximum of the coefficient can be taken separately for each row.
We only multiply the upper bound by a nonnegative physical square. -/
private theorem square_on_weighted_ball
    (x : Model 4) (r : ℝ) (D : Measure (Model 4))
    (hD : D ≪ (volume : Measure (Model 4)).restrict (Metric.ball x r))
    (Y : Model 4 → ℝ) (hY : Integrable Y D) (hp : ∀ z, 0 ≤ Y z)
    (B : Model 4 → ℝ) (hc : Continuous B)
    (X : Model 4 → ℝ)
    (hm : AEStronglyMeasurable X (volume.restrict (Metric.ball x r)))
    (hs : ∀ᵐ z ∂volume.restrict (Metric.ball x r), X z ^ 2 ≤ B z * Y z) :
    MemLp X 2 D := by
  have hne : (Metric.closedBall x |r|).Nonempty :=
    ⟨x, Metric.mem_closedBall_self (abs_nonneg r)⟩
  obtain ⟨y, _, hmax⟩ :=
    (isCompact_closedBall x |r|).exists_isMaxOn hne hc.continuousOn
  have hmD : AEStronglyMeasurable X D :=
    AEStronglyMeasurable.mono_ac hD hm
  apply (memLp_two_iff_integrable_sq hmD).2
  refine (hY.const_mul (B y)).mono' (hmD.pow 2) ?_
  have hballSet : MeasurableSet (Metric.ball x r) := Metric.isOpen_ball.measurableSet
  apply hD.ae_le
  filter_upwards [hs, ae_restrict_mem (μ := volume) hballSet]
    with z hz hball
  have hclosed : z ∈ Metric.closedBall x |r| :=
    Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hball).le.trans (le_abs_self r))
  have hB : B z ≤ B y := hmax hclosed
  change ‖X z ^ 2‖ ≤ B y * Y z
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hz.trans (mul_le_mul_of_nonneg_right hB (hp z))

theorem a_weighted_physical_square_dominates_all_four_rows_on_the_same_cover_ball :
    ∀ (P : Type u) [MeasurableSpace P] (μ : Measure P) (W : Set P)
      (x : Model 4) (r : ℝ) (q : Model 4 → P) (ρ : Model 4 → ℝ),
      let Ω := Metric.ball x r;
      let m := (volume : Measure (Model 4)).restrict Ω;
      let mρ := m.withDensity (fun z => ENNReal.ofReal (ρ z));
      Measurable q → Measure.map q mρ = μ.restrict W →
      Continuous ρ → (∀ z, 0 < ρ z) →
      ∀ F : P → ℝ, Integrable F μ → (∀ p, 0 ≤ F p) →
      ∀ B : Model 4 → Fin 4 → ℝ, (∀ i, Continuous (fun z => B z i)) →
      ∀ X : Model 4 → Fin 4 → ℝ,
        (∀ i, AEStronglyMeasurable (fun z => X z i) m) →
        (∀ᵐ z ∂m, ∀ i, X z i ^ 2 ≤ B z i * F (q z)) →
        ∀ i, MemLp (fun z => X z i) 2 m := by
  intro P _ μ W x r q ρ Ω m mρ hq hmap hc hp F hF hpos B hB X hX hs i
  have hpush : Integrable F (Measure.map q mρ) := by
    rw [hmap]
    exact hF.integrableOn
  have hcomp : Integrable (F ∘ q) mρ := hpush.comp_aemeasurable hq.aemeasurable
  have hac : mρ ≪ m := withDensity_absolutelyContinuous _ _
  have hrow : MemLp (fun z => X z i) 2 mρ :=
    square_on_weighted_ball x r mρ hac (F ∘ q) hcomp (fun z => hpos (q z))
      (fun z => B z i) (hB i) (fun z => X z i) (hX i) (hs.mono fun _ h => h i)
  obtain ⟨b, hb, hlower⟩ := lower_bound_on_ball x r ρ hc hp
  have hΩ : MeasurableSet Ω := Metric.isOpen_ball.measurableSet
  exact remove_density_from_square hΩ ρ hb hlower (fun z => X z i) hrow

private theorem checkedExpected :
  ∀ (P : Type u) [MeasurableSpace P] (μ : Measure P) (W : Set P)
      (x : Model 4) (r : ℝ) (q : Model 4 → P) (ρ : Model 4 → ℝ),
      let Ω := Metric.ball x r;
      let m := (volume : Measure (Model 4)).restrict Ω;
      let mρ := m.withDensity (fun z => ENNReal.ofReal (ρ z));
      Measurable q → Measure.map q mρ = μ.restrict W →
      Continuous ρ → (∀ z, 0 < ρ z) →
      ∀ F : P → ℝ, Integrable F μ → (∀ p, 0 ≤ F p) →
      ∀ B : Model 4 → Fin 4 → ℝ, (∀ i, Continuous (fun z => B z i)) →
      ∀ X : Model 4 → Fin 4 → ℝ,
        (∀ i, AEStronglyMeasurable (fun z => X z i) m) →
        (∀ᵐ z ∂m, ∀ i, X z i ^ 2 ≤ B z i * F (q z)) →
        ∀ i, MemLp (fun z => X z i) 2 m := a_weighted_physical_square_dominates_all_four_rows_on_the_same_cover_ball.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAWeightedPhysicalSquareDominatesAllFourRowsOnTheSameCoverBall
