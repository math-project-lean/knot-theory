import KnotHolonomy.ProofExecution20261113.OriginalTheFourFirstRowsBoundTheSameQuaternionSubsequenceOnOneClosedBall
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalEnergyBoundsTheNormalizedGaugeInEveryMovingWindow
import KnotHolonomy.ProofExecution20261113.OriginalTheOffAxisTestAndTheUnitComparisonGiveTheSameInteriorBudget
import KnotHolonomy.ProofExecution20261113.OriginalAllThreeStrongRowsSupplyOneWindowForTheOffAxisTest

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory Filter
open scoped _root_.Topology ContDiff ENNReal
open KnotHolonomy.ProofExecution20261113
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Quat" => Quaternion ℝ

open OriginalTheFourFirstRowsBoundTheSameQuaternionSubsequenceOnOneClosedBall
open OriginalThePhysicalEnergyBoundsTheNormalizedGaugeInEveryMovingWindow

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualContinuousGaugeIsEventuallyBetweenHalfAndTwoOnOneBall

open private threeRows rowControl smallWindow restrictComparison from
  KnotHolonomy.ProofExecution20261113.OriginalAllThreeStrongRowsSupplyOneWindowForTheOffAxisTest

open private one_integral_budget classical_bound from
  KnotHolonomy.ProofExecution20261113.OriginalTheOffAxisTestAndTheUnitComparisonGiveTheSameInteriorBudget

/-- The fourth row is controlled in the same spatial neighbourhood as the
three unscaled rows. Its bound need not enter the differential inequality. -/
private theorem commonWindow
    {x : E4} {U : Set E4} (hu : U ∈ 𝓝 x)
    {B C T : Fin 4 → ℕ → E4 → Quat} {t : ℕ → ℝ}
    (hB : ∀ i, StrongReadAt 3 x (B i))
    (hC : ∀ i, StrongReadAt 3 x (C i))
    (hT : ∀ i, StrongReadAt 3 x (T i))
    (ht : ∀ i, StrongReadAt 3 x (fun n z => t n • T i n z)) :
    ∃ R L S : ℝ, 0 < R ∧ 0 ≤ L ∧ 0 ≤ S ∧
      16 * R * (2 * L) ≤ 1 ∧ Metric.closedBall x R ⊆ U ∧
      ∀ n i, ∀ z ∈ Metric.closedBall x R,
        ‖B i n z‖ ≤ L ∧ ‖C i n z‖ ≤ L ∧ ‖T i n z‖ ≤ L ∧
        ‖t n • T i n z‖ ≤ S := by
  obtain ⟨L, hL, hrows⟩ := threeRows hB hC hT
  obtain ⟨S, hS, hscale⟩ :=
    rowControl (A := fun i n z => t n • T i n z) ht
  obtain ⟨V, _, hVU, hctrl, r, hr, hsmall, hclosed⟩ :=
    smallWindow hu _ (hrows.and hscale) L hL
  have hgeom : 16 * (4 * r) * (2 * L) ≤ 1 := by
    linarith only [hsmall]
  refine ⟨4 * r, L, S, by positivity, hL, hS, hgeom, hclosed.trans hVU, ?_⟩
  intro n i z hz
  obtain ⟨h₁, h₂⟩ := hctrl z (hclosed hz)
  obtain ⟨_, _, _, hb, hc, hres⟩ := h₁ n i
  exact ⟨hb, hc, hres, (h₂ n i).2⟩

/-- The representative equality is needed only almost everywhere. On
the closed ball the true pointwise unit condition implies the required
almost everywhere equality of the integrands. -/
private theorem sameIntegral
    {U : Set E4} {x : E4} {R : ℝ}
    (hsub : Metric.closedBall x R ⊆ U)
    {F w Y : E4 → Quat}
    (hunit : ∀ z ∈ U, ‖Y z‖ = 1)
    (he : ∀ᵐ z ∂(volume : Measure E4).restrict U, F z = w z * (Y z)⁻¹) :
    (∫ z in Metric.closedBall x R, ‖F z‖) =
      ∫ z in Metric.closedBall x R, ‖w z‖ := by
  have hle : (volume : Measure E4).restrict (Metric.closedBall x R) ≤
      volume.restrict U := Measure.restrict_mono hsub le_rfl
  have hlocal : ∀ᵐ z ∂(volume : Measure E4).restrict (Metric.closedBall x R),
      F z = w z * (Y z)⁻¹ := ae_mono hle he
  apply integral_congr_ae
  filter_upwards [hlocal, ae_restrict_mem measurableSet_closedBall] with z hz hmem
  rw [hz, norm_mul, norm_inv, hunit z (hsub hmem), inv_one, mul_one]

/-- Finiteness is used only after restricting to the compact ball.
In particular no size assumption on U is involved. -/
private theorem localBudget
    {U : Set E4} {x : E4} {R : ℝ}
    (hsub : Metric.closedBall x R ⊆ U)
    (F w b Y : ℕ → E4 → Quat)
    (hunit : ∀ n, ∀ z ∈ U, ‖Y n z‖ = 1)
    (he : ∀ n, ∀ᵐ z ∂(volume : Measure E4).restrict U, F n z = w n z * (Y n z)⁻¹)
    (hm : ∀ n, MemLp (w n) 2 (volume.restrict U) ∧
      (∀ᵐ z ∂(volume : Measure E4).restrict U, ‖b n z‖ = 1) ∧
      MemLp (w n - b n) 2 (volume.restrict U))
    (hl : Tendsto (fun n => (eLpNorm (w n - b n) 2 (volume.restrict U)).toReal)
      atTop (𝓝 0)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n, (∫ z in Metric.closedBall x R, ‖F n z‖) ≤ A := by
  let κ := (volume : Measure E4).restrict (Metric.closedBall x R)
  have hle : κ ≤ volume.restrict U := Measure.restrict_mono hsub le_rfl
  obtain ⟨hk, hlim⟩ := restrictComparison hle w b hm hl
  let _ : IsFiniteMeasure κ :=
    ⟨by
      change volume.restrict (Metric.closedBall x R) univ < (⊤ : ℝ≥0∞)
      rw [Measure.restrict_apply_univ]
      exact (isCompact_closedBall x R).measure_lt_top⟩
  obtain ⟨A, hA, hbudget⟩ :=
    one_integral_budget (μ := κ) (P := w) (b := b)
      (fun n => (hk n).1) (fun n => (hk n).2) hlim
  refine ⟨A, hA, ?_⟩
  intro n
  rw [sameIntegral hsub (hunit n) (he n)]
  exact hbudget n

/-- Apply the closed-ball estimate to F itself. We retain the bound for
every index and discard the separate subsequence conclusion. -/
private theorem uniformDerivative
    {x : E4} {U : Set E4} (hU : IsOpen U)
    {R L A : ℝ} (hr : 0 < R) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hsmall : 16 * R * (2 * L) ≤ 1)
    (hsub : Metric.closedBall x R ⊆ U)
    (B C T : Fin 4 → ℕ → E4 → Quat) (F : ℕ → E4 → Quat)
    (hd : ∀ n, ContDiffOn ℝ 1 (F n) U)
    (ha : ∀ n, (∫ z in Metric.closedBall x R, ‖F n z‖) ≤ A)
    (hrows : ∀ n i, ∀ z ∈ Metric.closedBall x R,
      ‖B i n z‖ ≤ L ∧ ‖C i n z‖ ≤ L ∧ ‖T i n z‖ ≤ L)
    (heq : ∀ n i z, z ∈ U →
      fderiv ℝ (F n) z (EuclideanSpace.single i (1 : ℝ)) =
        T i n z - B i n z * F n z + F n z * C i n z) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n, ∀ z ∈ Metric.closedBall x R,
      ‖fderiv ℝ (F n) z‖ ≤ D := by
  have hbound : ∀ n (i : Fin 4), ∀ z ∈ Metric.closedBall x R,
      ‖fderiv ℝ (F n) z (EuclideanSpace.single i (1 : ℝ))‖ ≤
        (2 * L) * (1 + ‖F n z‖) := by
    intro n i z hz
    obtain ⟨hb, hc, ht⟩ := hrows n i z hz
    rw [heq n i z (hsub hz)]
    exact classical_bound _ _ _ _ hL hb hc ht
  obtain ⟨D, hD, hfd, _, _⟩ :=
    the_four_first_rows_bound_the_same_quaternion_subsequence_on_one_closed_ball
      x R (2 * L) A hr (by positivity) hA hsmall U hU hsub F hd ha hbound
  exact ⟨D, hD, fun n z hz => (hfd n z hz).2⟩

/-- Restrict the physical identity to the open ball where the
normalization estimate is invoked. Nonvanishing follows from unitarity. -/
private theorem inverseOnBall
    {x : E4} {U : Set E4} {R : ℝ}
    (hsub : Metric.ball x R ⊆ U)
    {F w Y : E4 → Quat}
    (hy : ContDiffOn ℝ 1 Y U)
    (hu : ∀ z ∈ U, ‖Y z‖ = 1)
    (he : ∀ᵐ z ∂(volume : Measure E4).restrict U, F z = w z * (Y z)⁻¹) :
    let ν := (volume : Measure E4).restrict (Metric.ball x R)
    AEStronglyMeasurable (fun z => (Y z)⁻¹) ν ∧
      (∀ᵐ z ∂ν, ‖Y z‖ = 1) ∧
      (∀ᵐ z ∂ν, F z = w z * (Y z)⁻¹) := by
  intro ν
  have hne : ∀ z ∈ Metric.ball x R, Y z ≠ 0 := by
    intro z hz
    apply norm_ne_zero_iff.mp
    rw [hu z (hsub hz)]
    exact one_ne_zero
  have hc : ContinuousOn (fun z => (Y z)⁻¹) (Metric.ball x R) :=
    (hy.continuousOn.mono hsub).inv₀ hne
  have hle : ν ≤ volume.restrict U := Measure.restrict_mono hsub le_rfl
  refine ⟨hc.aestronglyMeasurable measurableSet_ball, ?_, ae_mono hle he⟩
  exact (ae_restrict_mem measurableSet_ball).mono fun z hz => hu z (hsub hz)

/-- A single positive threshold serves all indices. Taking its preimage
under the restricted error gives a tail estimate on the whole inner ball. -/
private theorem eventuallyClose
    {x : E4} {U : Set E4} {R D : ℝ} (hr : 0 < R) (hD : 0 ≤ D)
    (hsub : Metric.closedBall x R ⊆ U)
    (F w b Y : ℕ → E4 → Quat)
    (hd : ∀ n, ContDiffOn ℝ 1 (F n) U)
    (hy : ∀ n, ContDiffOn ℝ 1 (Y n) U)
    (hu : ∀ n, ∀ z ∈ U, ‖Y n z‖ = 1)
    (he : ∀ n, ∀ᵐ z ∂(volume : Measure E4).restrict U, F n z = w n z * (Y n z)⁻¹)
    (hm : ∀ n, MemLp (w n) 2 (volume.restrict U) ∧
      (∀ᵐ z ∂(volume : Measure E4).restrict U, ‖b n z‖ = 1) ∧
      MemLp (w n - b n) 2 (volume.restrict U))
    (hl : Tendsto (fun n => (eLpNorm (w n - b n) 2 (volume.restrict U)).toReal)
      atTop (𝓝 0))
    (hfd : ∀ n, ∀ z ∈ Metric.closedBall x R, ‖fderiv ℝ (F n) z‖ ≤ D) :
    ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall x (R / 2),
      |‖F n z‖ - 1| < 1 / 4 ∧ 1 / 2 ≤ ‖F n z‖ ∧ ‖F n z‖ ≤ 2 := by
  let O := Metric.ball x R
  let J := Metric.closedBall x (R / 2)
  let ν := (volume : Measure E4).restrict O
  have hJO : J ⊆ O := Metric.closedBall_subset_ball (half_lt_self hr)
  have hOK : O ⊆ Metric.closedBall x R := Metric.ball_subset_closedBall
  have hOU : O ⊆ U := hOK.trans hsub
  have hle : ν ≤ volume.restrict U := Measure.restrict_mono hOU le_rfl
  obtain ⟨hdata, hlim⟩ := restrictComparison hle w b hm hl
  obtain ⟨_ρ, _ψ, _, _, _, δ, hδ, hnormalize⟩ :=
    the_physical_energy_bounds_the_normalized_gauge_in_every_moving_window
      O J Metric.isOpen_ball (convex_ball x R) (isCompact_closedBall x (R / 2))
      hJO volume D hD
  have htail : ∀ᶠ n in atTop, (eLpNorm (w n - b n) 2 ν).toReal < δ :=
    hlim.eventually (gt_mem_nhds hδ)
  filter_upwards [htail] with n hn
  obtain ⟨hmeas, hunit, hrep⟩ := inverseOnBall hOU (hy n) (hu n) (he n)
  obtain ⟨_, hb, herr⟩ := hdata n
  have hdiff : ContDiffOn ℝ 1 (F n) O := (hd n).mono hOU
  have hbound : ∀ z ∈ O, ‖fderiv ℝ (F n) z‖ ≤ D :=
    fun z hz => hfd n z (hOK hz)
  have hpoint := hnormalize (w n) (b n) (Y n) (F n)
    hmeas hunit hrep hb herr hn hdiff hbound
  intro z hz
  obtain ⟨hclose, hlow, _⟩ := hpoint.1 z hz
  refine ⟨hclose, hlow, ?_⟩
  have hupper := (abs_lt.mp hclose).2
  linarith only [hupper]

/-- The differential estimate holds for every index. The two-sided norm
estimate holds on a tail of this same sequence, uniformly on one ball. -/
theorem the_actual_continuous_gauge_is_eventually_between_half_and_two_on_one_ball :
  ∀ (x : E4) (U : Set E4), IsOpen U → x ∈ U →
    let μ := (volume : Measure E4).restrict U
    ∀ (B C T : Fin 4 → ℕ → E4 → Quat)
      (F w b Y : ℕ → E4 → Quat) (t : ℕ → ℝ),
      (∀ i, StrongReadAt 3 x (B i)) →
      (∀ i, StrongReadAt 3 x (C i)) →
      (∀ i, StrongReadAt 3 x (T i)) →
      (∀ i, StrongReadAt 3 x (fun n z => t n • T i n z)) →
      (∀ n, ContDiffOn ℝ 1 (F n) U ∧ ContDiffOn ℝ 1 (Y n) U ∧
        (∀ z ∈ U, ‖Y n z‖ = 1) ∧
        (∀ᵐ z ∂μ, F n z = w n z * (Y n z)⁻¹) ∧
        MemLp (w n) 2 μ ∧ (∀ᵐ z ∂μ, ‖b n z‖ = 1) ∧ MemLp (w n - b n) 2 μ ∧
        ∀ i z, z ∈ U →
          fderiv ℝ (F n) z (EuclideanSpace.single i (1 : ℝ)) =
            T i n z - B i n z * F n z + F n z * C i n z) →
      Tendsto (fun n => (eLpNorm (w n - b n) 2 μ).toReal) atTop (𝓝 0) →
      ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ Metric.closedBall x r ⊆ U ∧
        (∀ n z, z ∈ Metric.closedBall x r →
          ‖fderiv ℝ (F n) z‖ ≤ K ∧ ∀ i, ‖t n • T i n z‖ ≤ K) ∧
        ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall x r,
          |‖F n z‖ - 1| < 1 / 4 ∧ 1 / 2 ≤ ‖F n z‖ ∧ ‖F n z‖ ≤ 2 := by
  intro x U hU hx μ B C T F w b Y t hB hC hT ht hdata hl
  obtain ⟨R, L, S, hr, hL, hS, hsmall, hsub, hrows⟩ :=
    commonWindow (hU.mem_nhds hx) (t := t) hB hC hT ht
  have hd : ∀ n, ContDiffOn ℝ 1 (F n) U := fun n => (hdata n).1
  have hy : ∀ n, ContDiffOn ℝ 1 (Y n) U := fun n => (hdata n).2.1
  have hu : ∀ n, ∀ z ∈ U, ‖Y n z‖ = 1 := fun n => (hdata n).2.2.1
  have he : ∀ n, ∀ᵐ z ∂μ, F n z = w n z * (Y n z)⁻¹ :=
    fun n => (hdata n).2.2.2.1
  have hm : ∀ n, MemLp (w n) 2 μ ∧ (∀ᵐ z ∂μ, ‖b n z‖ = 1) ∧
      MemLp (w n - b n) 2 μ := by
    intro n
    obtain ⟨hw, hb, herr, _⟩ := (hdata n).2.2.2.2
    exact ⟨hw, hb, herr⟩
  have heq : ∀ n i z, z ∈ U →
      fderiv ℝ (F n) z (EuclideanSpace.single i (1 : ℝ)) =
        T i n z - B i n z * F n z + F n z * C i n z :=
    fun n => (hdata n).2.2.2.2.2.2.2
  obtain ⟨A, hA, ha⟩ := localBudget hsub F w b Y hu he hm hl
  have hcoeff : ∀ n i, ∀ z ∈ Metric.closedBall x R,
      ‖B i n z‖ ≤ L ∧ ‖C i n z‖ ≤ L ∧ ‖T i n z‖ ≤ L := by
    intro n i z hz
    obtain ⟨hb, hc, hres, _⟩ := hrows n i z hz
    exact ⟨hb, hc, hres⟩
  obtain ⟨D, hD, hfd⟩ :=
    uniformDerivative hU hr hL hA hsmall hsub B C T F hd ha hcoeff heq
  have htail := eventuallyClose hr hD hsub F w b Y hd hy hu he hm hl hfd
  have hinner : Metric.closedBall x (R / 2) ⊆ Metric.closedBall x R :=
    Metric.closedBall_subset_closedBall (half_lt_self hr).le
  refine ⟨R / 2, max D S, half_pos hr, hS.trans (le_max_right _ _),
    hinner.trans hsub, ?_, htail⟩
  intro n z hz
  have hzR := hinner hz
  refine ⟨(hfd n z hzR).trans (le_max_left _ _), ?_⟩
  intro i
  exact (hrows n i z hzR).2.2.2.trans (le_max_right _ _)

private theorem checkedExpected :
  ∀ (x : E4) (U : Set E4), IsOpen U → x ∈ U →
    let μ := (volume : Measure E4).restrict U
    ∀ (B C T : Fin 4 → ℕ → E4 → Quat)
      (F w b Y : ℕ → E4 → Quat) (t : ℕ → ℝ),
      (∀ i, StrongReadAt 3 x (B i)) →
      (∀ i, StrongReadAt 3 x (C i)) →
      (∀ i, StrongReadAt 3 x (T i)) →
      (∀ i, StrongReadAt 3 x (fun n z => t n • T i n z)) →
      (∀ n, ContDiffOn ℝ 1 (F n) U ∧ ContDiffOn ℝ 1 (Y n) U ∧
        (∀ z ∈ U, ‖Y n z‖ = 1) ∧
        (∀ᵐ z ∂μ, F n z = w n z * (Y n z)⁻¹) ∧
        MemLp (w n) 2 μ ∧ (∀ᵐ z ∂μ, ‖b n z‖ = 1) ∧ MemLp (w n - b n) 2 μ ∧
        ∀ i z, z ∈ U →
          fderiv ℝ (F n) z (EuclideanSpace.single i (1 : ℝ)) =
            T i n z - B i n z * F n z + F n z * C i n z) →
      Tendsto (fun n => (eLpNorm (w n - b n) 2 μ).toReal) atTop (𝓝 0) →
      ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ Metric.closedBall x r ⊆ U ∧
        (∀ n z, z ∈ Metric.closedBall x r →
          ‖fderiv ℝ (F n) z‖ ≤ K ∧ ∀ i, ‖t n • T i n z‖ ≤ K) ∧
        ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall x r,
          |‖F n z‖ - 1| < 1 / 4 ∧ 1 / 2 ≤ ‖F n z‖ ∧ ‖F n z‖ ≤ 2 := the_actual_continuous_gauge_is_eventually_between_half_and_two_on_one_ball

end KnotHolonomy.ProofExecution20261113.OriginalTheActualContinuousGaugeIsEventuallyBetweenHalfAndTwoOnOneBall
