import KnotHolonomy.ProofExecution20261113.OriginalAxisRecenteringRetainsItsActualMovingPlateau
import KnotHolonomy.ProofExecution20261113.OriginalSmallAxisChartsDetectTheirActualPlateauMass
import KnotHolonomy.ProofExecution20261113.OriginalSmallCenteredChartsKeepTheirActualDeckDomains

noncomputable section
open Filter Set MeasureTheory KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 8500000

namespace KnotHolonomy.ProofExecution20261113.OriginalAxisPlateauSelectsItsActualPositiveSmallChart

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball ClosedBall)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck)

def ExpectedActualMovingAxisPlateauSelectsItsSamePositiveSmallChart : Prop :=
  ∀ (ν : ℕ) [NeZero ν] (x₀ : E4) (y z : ℕ → E4) (ρ : ℕ → ℝ)
    (e : ℕ → E4 → ℝ) (R C α : ℝ),
    0 < R → 0 ≤ C → 0 < α →
    Tendsto y atTop (𝓝 x₀) → Tendsto ρ atTop (𝓝 0) → (∀ n, 0 < ρ n) →
    (∀ n, ASDGeometry.normalProjection (z n - x₀) = 0) →
    (∀ n, ‖y n - z n‖ ≤ C * ρ n) →
    (∀ n, Integrable (e n) (volume : Measure E4)) →
    (∀ n x, 0 ≤ e n x) →
    (∀ n, (∫ x in Metric.closedBall (y n) (ρ n), e n x) = α) →
    (∀ n (w : E4), w ∈ Metric.closedBall x₀ R → ∀ τ ≤ ρ n,
      ((volume : Measure E4).withDensity (fun a => ENNReal.ofReal (e n a)))
        (Metric.closedBall w τ) ≤ ENNReal.ofReal α) →
    let L : ℝ := 8 * (C + 1)
    let s := fun n => L * ρ n
    let u := fun n => (s n)⁻¹ • (y n - z n)
    let ψ := fun n (x : E4) => z n + s n • x
    let eAxis := fun n x => s n ^ 4 * e n (ψ n x)
    let P := fun n => Metric.closedBall (u n) L⁻¹
    let K := Metric.closedBall (0 : E4) (1 / 8)
    ∃ (centers : Finset E4) (radius : E4 → ℝ) (c uLim : E4) (t : ℕ → ℕ) (β : ℝ),
      let r := radius c
      let core := Metric.closedBall c (r / 8)
      let zLoc := fun n => z (t n) + s (t n) • c
      let sLoc := fun n => s (t n) * r
      let φ := fun n (x : E4) => zLoc n + sLoc n • x
      let eLoc := fun n x => sLoc n ^ 4 * e (t n) (φ n x)
      let orbitPhysical := fun n (γ : ZMod ν) =>
        x₀ + integerDeck ν (Int.ofNat γ.val) (zLoc n - x₀)
      StrictMono t ∧ Tendsto (u ∘ t) atTop (𝓝 uLim) ∧
      Metric.closedBall uLim L⁻¹ ⊆ K ∧ (∀ n, P n ⊆ K) ∧
      (centers : Set E4) ⊆ K ∧ c ∈ centers ∧ K ⊆ ⋃ w ∈ centers, Metric.ball w (radius w / 8) ∧
      (∀ w ∈ centers, 0 < radius w ∧ radius w ≤ L⁻¹) ∧
      0 < α / (centers.card : ℝ) ∧ α / (centers.card : ℝ) ≤ β ∧ β ≤ α ∧
      Tendsto zLoc atTop (𝓝 x₀) ∧ (∀ n, 0 < sLoc n ∧ sLoc n ≤ 1) ∧
      Tendsto sLoc atTop (𝓝 0) ∧
      (∀ n, ψ (t n) '' P (t n) = Metric.closedBall (y (t n)) (ρ (t n))) ∧
      (∀ n, α / (centers.card : ℝ) ≤ (∫ x in P (t n) ∩ core, eAxis (t n) x)) ∧
      (∀ n x, φ n x = ψ (t n) (c + r • x) ∧ eLoc n x = r ^ 4 * eAxis (t n) (c + r • x)) ∧
      (∀ n, Integrable (eLoc n) (volume : Measure E4) ∧ (∫ x in Ball, eLoc n x) ≤ α) ∧
      (∀ n (Q : Set E4), MeasurableSet Q →
        (∫ x in Q, eLoc n x) = (∫ x in (fun w : E4 => c + r • w) '' Q, eAxis (t n) x) ∧
        (∫ x in Q, eLoc n x) = (∫ x in φ n '' Q, e (t n) x)) ∧
      (∀ n, α / (centers.card : ℝ) ≤ ∫ x in Metric.closedBall (0 : E4) (1 / 8), eLoc n x) ∧
      Tendsto (fun n => ∫ x in Metric.closedBall (0 : E4) (1 / 8), eLoc n x) atTop (𝓝 β) ∧
      (ASDGeometry.normalProjection c = 0 →
        ∀ n (k : ℤ) (x : E4),
          φ n (integerDeck ν k x) = x₀ + integerDeck ν k (φ n x - x₀)) ∧
      (ASDGeometry.normalProjection c ≠ 0 →
        ∀ n,
          (∀ γ δ : ZMod ν, γ ≠ δ →
            Disjoint (Metric.closedBall (orbitPhysical n γ) (sLoc n))
              (Metric.closedBall (orbitPhysical n δ) (sLoc n))) ∧
          ∀ (γ : ZMod ν) (x : E4), x ∈ Metric.closedBall (orbitPhysical n γ) (sLoc n) →
            ASDGeometry.normalProjection (x - x₀) ≠ 0)


set_option Elab.async false

open OriginalMovingConcentrationUsesItsActualDeckOrbit
  (the_actual_tangential_projection_gives_the_original_fixed_center)
open OriginalAxisRecenteringRetainsItsActualMovingPlateau
  (the_same_actual_axis_shift_retains_its_original_positive_plateau)
open OriginalSmallAxisChartsDetectTheirActualPlateauMass
  (the_actual_small_full_charts_have_a_finite_protected_core_cover
    the_actual_small_axis_chart_keeps_its_physical_scale_and_energy
    the_same_actual_finite_small_core_cover_detects_its_positive_plateau)
open OriginalSmallCenteredChartsKeepTheirActualDeckDomains
  (the_actual_local_radius_separates_the_original_off_axis_deck_windows
    the_same_actual_small_centered_charts_transport_their_physical_deck_domains
    the_actual_small_axis_local_rescale_intertwines_the_same_integer_deck)

private theorem actual_axis_center_is_deck_fixed (ν : ℕ) [NeZero ν] (x₀ z : E4)
    (hz : ASDGeometry.normalProjection (z - x₀) = 0) :
    ∀ k : ℤ, integerDeck ν k (z - x₀) = z - x₀ := by
  let zTang := x₀ + ASDGeometry.tangentialProjection (z - x₀)
  have hTang := the_actual_tangential_projection_gives_the_original_fixed_center ν x₀ z
  have hDiff : z - zTang = ASDGeometry.normalInclusion (ASDGeometry.normalProjection (z - x₀)) :=
    hTang.2.1
  have hEq : z = zTang := sub_eq_zero.mp (by rw [hDiff, hz, map_zero])
  have hFixed (k : ℤ) : integerDeck ν k (zTang - x₀) = zTang - x₀ := hTang.1 k
  intro k
  simpa only [← hEq] using hFixed k

/-- Select a positive protected core along the original axis-recentered plateau sequence. -/
theorem the_same_actual_moving_axis_plateau_selects_its_positive_small_chart :
    ExpectedActualMovingAxisPlateauSelectsItsSamePositiveSmallChart := by
  classical
  intro ν hν x₀ y z ρ e R C α hR hC hα hy hρ hρPos hAxisZ hOffset he hNonneg
    hPlat hSmall L s u ψ eAxis P K
  have hL : 0 < L := by
    change 0 < 8 * (C + 1)
    positivity
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨hz, hs, hsLim, _, hP, hAxisIntegral, hPlateau, hBound, k, uLim, hk, hu, hULim⟩ :=
    the_same_actual_axis_shift_retains_its_original_positive_plateau ν x₀ y z ρ e R C α
      hR hC hα hy hρ hρPos (fun n => actual_axis_center_is_deck_fixed ν x₀ (z n) (hAxisZ n))
      hOffset he hNonneg hPlat hSmall

  -- Pick all chart radii before taking the protected core subsequence.
  choose radius hRadius using fun c : E4 =>
    the_actual_local_radius_separates_the_original_off_axis_deck_windows ν c L⁻¹
      (inv_pos.mpr hL)
  obtain ⟨centers, hCenters, hRadiusAt, hOpenCover⟩ :=
    the_actual_small_full_charts_have_a_finite_protected_core_cover K radius L⁻¹ hK
      (fun c _ => ⟨(hRadius c).1, (hRadius c).2.1⟩)
  let coreAt := fun c : E4 => Metric.closedBall c (radius c / 8)
  have hClosedCover : K ⊆ ⋃ c ∈ centers, coreAt c := by
    intro x hx
    obtain ⟨c, hc⟩ := Set.mem_iUnion.1 (hOpenCover hx)
    obtain ⟨hcC, hcBall⟩ := Set.mem_iUnion.1 hc
    exact Set.mem_iUnion.2 ⟨c, Set.mem_iUnion.2 ⟨hcC, Metric.ball_subset_closedBall hcBall⟩⟩
  have hAxisNonneg (n : ℕ) (x : E4) : 0 ≤ eAxis n x :=
    mul_nonneg (pow_nonneg (hs n).le 4) (hNonneg n (ψ n x))
  have hCoreUpper : ∀ᶠ n in atTop, ∀ c ∈ centers,
      (∫ x in coreAt c, eAxis (k n) x) ≤ α := by
    filter_upwards [hk.tendsto_atTop.eventually (hBound K hK)] with n hn
    intro c hc
    have hRadiusLe : radius c / 8 ≤ L⁻¹ :=
      (div_le_self (hRadiusAt c hc).1.le (by norm_num)).trans (hRadiusAt c hc).2
    exact hn c (hCenters hc) (radius c / 8) hRadiusLe
  obtain ⟨c, j, β, hc, hj, hLower, hβLower, hβUpper, hOverlap, hβLim⟩ :=
    the_same_actual_finite_small_core_cover_detects_its_positive_plateau
      K centers radius (P ∘ k) (eAxis ∘ k) α hα
      (fun n => ⟨Metric.isClosed_closedBall.measurableSet, (hP (k n)).1⟩)
      (fun n => (hAxisIntegral (k n)).1) (fun n => hAxisNonneg (k n))
      (fun n => (hPlateau (k n)).2) hClosedCover hCoreUpper
  let r := radius c
  have hr : 0 < r := (hRadiusAt c hc).1
  have hrCap : r ≤ L⁻¹ := (hRadiusAt c hc).2
  let f := k ∘ j
  have hf : StrictMono f := hk.comp hj
  have hLocalScale : Tendsto (fun n => s (f n) * r) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_mul] using
      (hsLim.comp hf.tendsto_atTop).mul (tendsto_const_nhds (x := r))
  have hEventuallyChart :=
    the_actual_small_axis_chart_keeps_its_physical_scale_and_energy
      K z s e L⁻¹ α hK hs he hNonneg (hBound K hK)

  -- Use one common tail for the chart energy and physical scale bounds.
  obtain ⟨N, hTail⟩ := eventually_atTop.1
    ((hf.tendsto_atTop.eventually hEventuallyChart).and
      (hLocalScale.eventually_lt_const zero_lt_one))
  let shift := fun n : ℕ => n + N
  have hShift : StrictMono shift := fun _ _ h => Nat.add_lt_add_right h N
  have hShiftLower (n : ℕ) : N ≤ shift n := Nat.le_add_left N n
  let t := f ∘ shift
  have ht : StrictMono t := hf.comp hShift
  refine ⟨centers, radius, c, uLim, t, β, ?_⟩
  intro rFinal core zLoc sLoc φ eLoc orbitPhysical
  have hLocal (n : ℕ) := (hTail (shift n) (hShiftLower n)).1 c (hCenters hc) r hr hrCap
  have huFinal : Tendsto (u ∘ t) atTop (𝓝 uLim) :=
    (hu.comp hj.tendsto_atTop).comp hShift.tendsto_atTop
  have hzLoc : Tendsto zLoc atTop (𝓝 x₀) := by
    simpa only [zLoc, Function.comp_apply, zero_smul, add_zero] using
      (hz.comp ht.tendsto_atTop).add ((hsLim.comp ht.tendsto_atTop).smul (tendsto_const_nhds (x := c)))
  have hsLoc (n : ℕ) : 0 < sLoc n ∧ sLoc n ≤ 1 :=
    ⟨mul_pos (hs (t n)) hr, (hTail (shift n) (hShiftLower n)).2.le⟩
  have hsLocLim : Tendsto sLoc atTop (𝓝 0) := hLocalScale.comp hShift.tendsto_atTop
  have hFinalOverlap (n : ℕ) :
      α / (centers.card : ℝ) ≤ ∫ x in P (t n) ∩ core, eAxis (t n) x :=
    hOverlap (shift n)
  have hLocalCoreMass (n : ℕ) :
      (∫ x in Metric.closedBall (0 : E4) (1 / 8), eLoc n x) =
        ∫ x in core, eAxis (t n) x := by
    have hChange := (hLocal n).2.2.1
      (Metric.closedBall (0 : E4) (1 / 8)) Metric.isClosed_closedBall.measurableSet
    have hImage : (fun w : E4 => c + r • w) '' Metric.closedBall (0 : E4) (1 / 8) = core :=
      (hLocal n).2.2.2.2.1
    rw [hImage] at hChange
    exact hChange.1
  have hLocalCoreLower (n : ℕ) :
      α / (centers.card : ℝ) ≤ ∫ x in Metric.closedBall (0 : E4) (1 / 8), eLoc n x := by
    rw [hLocalCoreMass n]
    exact (hFinalOverlap n).trans
      (setIntegral_mono_set (hAxisIntegral (t n)).1.integrableOn
        (Eventually.of_forall (hAxisNonneg (t n))) (Eventually.of_forall Set.inter_subset_right))
  have hLocalCoreLim :
      Tendsto (fun n => ∫ x in Metric.closedBall (0 : E4) (1 / 8), eLoc n x) atTop (𝓝 β) :=
    (tendsto_congr' (Eventually.of_forall hLocalCoreMass)).2
      (hβLim.comp hShift.tendsto_atTop)

  refine ⟨ht, huFinal, hULim, fun n => (hP n).1, hCenters, hc, hOpenCover, hRadiusAt,
    hLower, hβLower, hβUpper, hzLoc, hsLoc, hsLocLim, fun n => (hPlateau (t n)).1,
    hFinalOverlap, ?_, ?_, ?_, hLocalCoreLower, hLocalCoreLim, ?_, ?_⟩
  · intro n x
    exact ⟨((hLocal n).1 x).1.symm, ((hLocal n).1 x).2.symm⟩
  · intro n
    exact ⟨(hLocal n).2.1, (hLocal n).2.2.2.2.2⟩
  · intro n Q hQ
    exact (hLocal n).2.2.1 Q hQ
  · intro hAxis n
    exact (the_actual_small_axis_local_rescale_intertwines_the_same_integer_deck
      ν x₀ (z (t n)) c (s (t n)) r (hAxisZ (t n)) hAxis).2.2
  · intro hOff n
    have hChosen := (hRadius c).2.2.2 hOff
    have hTransport := the_same_actual_small_centered_charts_transport_their_physical_deck_domains
      ν x₀ (z (t n)) c (s (t n)) r (hs (t n)) hr (hAxisZ (t n))
    exact ⟨fun γ δ hNe => hTransport.2.2.1 γ δ (hChosen.1 γ δ hNe),
      fun γ => hTransport.2.2.2 γ (hChosen.2 γ)⟩

end KnotHolonomy.ProofExecution20261113.OriginalAxisPlateauSelectsItsActualPositiveSmallChart
