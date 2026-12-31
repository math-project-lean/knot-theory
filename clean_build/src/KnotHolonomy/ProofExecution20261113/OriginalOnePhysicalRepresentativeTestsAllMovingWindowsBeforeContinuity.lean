import KnotHolonomy.ProofExecution20261113.OriginalTheOnePhysicalReadInEveryRegularLiftNeedsNoLowerBound
import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalGaugeReadsBothScalesOnTheVerySameWindow
import KnotHolonomy.ProofExecution20261113.OriginalTheRawMovingPhysicalPairSuppliesTheActualSubsequenceWindow

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000000

open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (Gram firstPairs)
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4 firstWeakJet)
open Set Filter Metric MeasureTheory
open scoped ContDiff InnerProductSpace Classical _root_.Topology Matrix Matrix.Norms.Elementwise
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (Ball)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
  (StrongReadAt)
local notation "Quat" => Quaternion ℝ
open OriginalOnePhysicalGaugeReadsBothScalesOnTheVerySameWindow
open OriginalTheOnePhysicalReadInEveryRegularLiftNeedsNoLowerBound
open private puncturedMeasure from
  KnotHolonomy.ProofExecution20261113.OriginalBoundedPhysicalRowsSelectOneStrongGaugeWithoutASmallnessHypothesis
open private reindexRead from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames
open private unitTransition boundThroughAxis from
  KnotHolonomy.ProofExecution20261113.OriginalTheRawMovingPhysicalPairSuppliesTheActualSubsequenceWindow

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalRepresentativeTestsAllMovingWindowsBeforeContinuity

/-- A real isometric frame fixing the unit preserves the observed coordinate. -/
private theorem readReal (A : Quat ≃ₗᵢ[ℝ] Quat) (hA : A 1 = 1) (q : Quat) :
    q.re = (A q).re := by
  have h := A.inner_map_map q 1
  rw [hA] at h
  simpa only [Quaternion.inner_def, star_one, mul_one] using h.symm

/-- The two almost-everywhere identifications have different domains.
Restrict both to the open part of the selected ball where the lift is regular. -/
private theorem readOnOverlap
    (raw g : E4 → Quat)
    (hread :
      ∀ (U : Set E4) (χ : E4 → E4) (A : E4 → Quat ≃ₗᵢ[ℝ] Quat)
        (F Y : E4 → Quat), IsOpen U →
        (∀ z ∈ U, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
        (∀ u : Quat, ContinuousOn (fun z => A z u) U) →
        ContinuousOn F U → ContinuousOn Y U →
        (∀ z ∈ U, ‖Y z‖ = 1) →
        (∀ᵐ z ∂volume.restrict U,
          F z = A z (raw (χ z)) * (Y z)⁻¹) →
        ContinuousOn (g ∘ χ) U ∧
        ContinuousOn (g) (χ '' U) ∧
        (g =ᵐ[volume.restrict (χ '' U)] raw) ∧
        ∀ z ∈ U,
          A z (g (χ z)) = F z * Y z ∧
          ‖g (χ z)‖ = ‖F z‖ ∧
          (F z ≠ 0 →
            (‖F z‖⁻¹ • F z) * Y z =
              ‖A z (g (χ z))‖⁻¹ • A z (g (χ z))))
    (O W : Set E4) (hO : IsOpen O) (hW : IsOpen W)
    (χ : E4 → E4) (A : E4 → Quat ≃ₗᵢ[ℝ] Quat)
    (hχ : ∀ z ∈ W, ContDiffAt ℝ 1 χ z ∧
      (fderiv ℝ χ z).IsInvertible ∧ A z 1 = 1)
    (hA : ∀ u, ContinuousOn (fun z => A z u) W)
    (w F : E4 → Quat)
    (hw : ∀ᵐ z ∂volume.restrict W, w z = A z (raw (χ z)))
    (hF : F =ᵐ[volume.restrict O] (fun z => w z * (1 : Quat)⁻¹))
    (hc : ContinuousOn F O) :
    ∀ z ∈ O ∩ W, (g (χ z)).re = (F z).re ∧ ‖g (χ z)‖ = ‖F z‖ := by
  have hleft : (volume : Measure E4).restrict (O ∩ W) ≤ volume.restrict O :=
    Measure.restrict_mono inter_subset_left le_rfl
  have hright : (volume : Measure E4).restrict (O ∩ W) ≤ volume.restrict W :=
    Measure.restrict_mono inter_subset_right le_rfl
  have hae : ∀ᵐ z ∂volume.restrict (O ∩ W),
      F z = A z (raw (χ z)) * (1 : Quat)⁻¹ := by
    filter_upwards [ae_mono hleft hF, ae_mono hright hw] with z hz he
    change F z = w z * (1 : Quat)⁻¹ at hz
    rw [hz, he]
  have h := hread (O ∩ W) χ A F (fun _ => 1) (hO.inter hW)
    (fun z hz => ⟨(hχ z hz.2).1, (hχ z hz.2).2.1⟩)
    (fun u => (hA u).mono inter_subset_right)
    (hc.mono inter_subset_left) continuousOn_const (fun _ _ => norm_one) hae
  intro z hz
  obtain ⟨heq, hnorm, _⟩ := h.2.2.2 z hz
  refine ⟨?_, hnorm⟩
  have hframe : A z (g (χ z)) = F z := by
    simpa only [mul_one] using heq
  exact (readReal (A z) (hχ z hz.2).2.2 (g (χ z))).trans
    (congrArg (fun q : Quat => q.re) hframe)

/-- The physical bound is used only on the regular set. The full-measure
punctured domain need not contain the center of the selected ball. -/
private theorem normOnBall
    (U V O W : Set E4) (hO : IsOpen O) (hOU : O ⊆ U)
    (hV : IsOpen V) (hVW : V ⊆ W)
    (hμ : volume.restrict V = volume.restrict U)
    (F w q : E4 → Quat)
    (hc : ContinuousOn F O)
    (hF : F =ᵐ[volume.restrict O] (fun z => w z * (1 : Quat)⁻¹))
    (hn : ∀ z ∈ O ∩ W, ‖q z‖ = ‖F z‖)
    (hb : ∀ z ∈ W, ‖q z‖ ≤ 2) :
    ∀ z ∈ O, ‖F z‖ ≤ 2 := by
  have hmem : ∀ᵐ z ∂volume.restrict U, z ∈ V := by
    rw [← hμ]
    exact ae_restrict_mem hV.measurableSet
  have hle : (volume : Measure E4).restrict O ≤ volume.restrict U :=
    Measure.restrict_mono hOU le_rfl
  have hrep : F =ᵐ[volume.restrict O] w := by
    filter_upwards [hF] with z hz
    change F z = w z * (1 : Quat)⁻¹ at hz
    simpa only [inv_one, mul_one] using hz
  apply boundThroughAxis O O O hO (Subset.refl O) rfl F w hc hrep
  filter_upwards [ae_restrict_mem hO.measurableSet, ae_mono hle hmem, hrep]
    with z hz hv he
  have hw := hVW hv
  rw [← he, ← hn z ⟨hz, hw⟩]
  exact hb z hw

/-- Request a radius strictly inside the selected ball. Each actual
observation may choose its own lift in the moving regular domain. -/
private theorem liftObservation
    (X Y : Type) [MetricSpace Y] (ι : X → Y)
    (q : ℕ → E4 → Quat) (π : ℕ → X → E4) (p : Y)
    (x₀ : E4) (δ : ℝ) (hδ : 0 < δ)
    (W : ℕ → Set E4) (χ : ℕ → E4 → E4)
    (F : ℕ → E4 → Quat) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (heq : ∀ n, ∀ z ∈ Metric.ball x₀ δ ∩ W (σ n),
      (q (σ n) (χ (σ n) z)).re = (F n z).re)
    (hobs : ∀ ρ : ℝ, 0 < ρ → ∃ H : Set Y, IsOpen H ∧ p ∈ H ∧
      ∀ᶠ n in atTop, ∀ x : X, ι x ∈ H →
        ∃ z ∈ Metric.closedBall x₀ ρ, z ∈ W n ∧ π n x = χ n z) :
    ∀ ρ : ℝ, 0 < ρ → ∃ H : Set Y, IsOpen H ∧ p ∈ H ∧
      ∀ᶠ n in atTop, ∀ x : X, ι x ∈ H →
        ∃ z ∈ Metric.closedBall x₀ ρ, (q (σ n) (π (σ n) x)).re = (F n z).re := by
  intro ρ hρ
  let r := min ρ (δ / 2)
  have hr : 0 < r := lt_min hρ (half_pos hδ)
  have hrρ : r ≤ ρ := min_le_left _ _
  have hrδ : r < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  obtain ⟨H, hH, hp, hlocal⟩ := hobs r hr
  refine ⟨H, hH, hp, ?_⟩
  filter_upwards [hσ.tendsto_atTop.eventually hlocal] with n hn
  intro x hx
  obtain ⟨z, hz, hzV, hvalue⟩ := hn x hx
  have hzO : z ∈ Metric.ball x₀ δ :=
    Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) hrδ)
  have hzρ : z ∈ Metric.closedBall x₀ ρ :=
    Metric.closedBall_subset_closedBall hrρ hz
  refine ⟨z, hzρ, ?_⟩
  rw [hvalue]
  exact heq n z ⟨hzO, hzV⟩

theorem one_physical_representative_tests_all_moving_windows_before_continuity :
∀ (I : Type) (raw : I → E4 → Quat),
  ∃ g : I → E4 → Quat, (∀ n : I,
      (∀ U : Set E4, IsOpen U → ∀ f : E4 → Quat, ContinuousOn f U →
        (f =ᵐ[volume.restrict U] raw n) → EqOn (g n) f U) ∧
      ∀ (U : Set E4) (χ : E4 → E4) (A : E4 → Quat ≃ₗᵢ[ℝ] Quat)
        (F Y : E4 → Quat), IsOpen U →
        (∀ z ∈ U, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
        (∀ u : Quat, ContinuousOn (fun z => A z u) U) →
        ContinuousOn F U → ContinuousOn Y U →
        (∀ z ∈ U, ‖Y z‖ = 1) →
        (∀ᵐ z ∂volume.restrict U,
          F z = A z (raw n (χ z)) * (Y z)⁻¹) →
        ContinuousOn (g n ∘ χ) U ∧
        ContinuousOn (g n) (χ '' U) ∧
        (g n =ᵐ[volume.restrict (χ '' U)] raw n) ∧
        ∀ z ∈ U,
          A z (g n (χ z)) = F z * Y z ∧
          ‖g n (χ z)‖ = ‖F z‖ ∧
          (F z ≠ 0 →
            (‖F z‖⁻¹ • F z) * Y z =
              ‖A z (g n (χ z))‖⁻¹ • A z (g n (χ z)))) ∧
  ∀ (X Y : Type) [MetricSpace Y] (ι : X → Y) (l : ℕ → ℕ)
      (idx : ℕ → I) (π : ℕ → X → E4) (p : Y),
  let f := fun n x => (g (idx n) (π n x)).re
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
    (U : Set E4) (x₀ : E4) (R₀ ε : ℝ)
    (G : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ)
    (D₁ : Fin 4 → ℕ → E4 → Quaternion ℝ)
    (_b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (_coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (r' : ℕ → Fin 4 → E4 → Quaternion ℝ)
    (a : ℕ → Fin 4 → Fin 4 → E4 → Quaternion ℝ)
    (w : ℕ → E4 → Quaternion ℝ),
  let normal := fun x : E4 => (WithLp.ofLp (split x)).2
  let Z := {x : E4 | normal x = 0}
  let C := fun i n z => B i z + D₁ i n z
  let A := fun n i => C i n
  let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ)
    (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
  let D := fun (C E : Fin 4 → E4 → Quaternion ℝ)
    (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
      d i v x + E i x * v x - v x * C i x
  let J := fun (z : Fin 4 → Fin 4 → E4 → Quaternion ℝ)
    (C : Fin 4 → E4 → Quaternion ℝ)
    (x : E4) (i j : Fin 4) =>
      z i j x - z j i x + C i x * C j x - C j x * C i x
  let E₀ := fun (W : Set E4) n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
  let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
  let V := U \ Z
  let μ := volume.restrict V
  (IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ball ∧ 0 < R₀ ∧
  Metric.closedBall x₀ R₀ ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
  |ε| = 1 ∧
  ContDiffOn ℝ ∞ G U ∧ (∀ x ∈ U, (G x).PosDef) ∧
  ContDiffOn ℝ ∞ ρ U ∧ (∀ i, ContDiffOn ℝ ∞ (B i) U) ∧
  G x₀ = 1 ∧ ρ x₀ = 1 ∧
  (∀ x ∈ U, ∀ i j, J (fun i j => d i (B j)) B x i j = 0) ∧
  (∀ j, StrongReadAt 3 x₀ (C j)) ∧
  (∀ i, StrongReadAt 3 x₀ (fun n z => ((l n : ℝ) ^ 2) • D₁ i n z)) ∧
  (∀ n,
        (∀ i, MemLp (r' n i) 2 (volume.restrict U)) ∧
        (∀ O : Set E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
          ∀ i j, MemLp (a n i j) 2 (volume.restrict O) ∧
            weakSixLocalDirection O (A n j) (a n i j) i) ∧
        (∀ᵐ x ∂μ, ∀ k : Fin 3,
          J (a n) (A n) x (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
            ε • (∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q •
              J (a n) (A n) x (pairFirst q) (pairSecond q)) = 0) ∧
        (∀ i, ContinuousOn (A n i) V) ∧
        MemLp (w n) 2 μ ∧
        (∀ φ : E4 → Quaternion ℝ,
          ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
          (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
            (∫ x, ⟪w n x, D (A n) B i φ x⟫_ℝ ∂μ) = 0) ∧
          (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, D (A n) B j φ x⟫_ℝ ∂μ) = 0)) ∧
    (∀ x ∈ U, 0 < ρ x) ∧
    (∀ n i, ContinuousOn (C i n) U) ∧
    (∀ n i z, z ∈ U → (B i z).re = 0 ∧ (C i n z).re = 0) ∧
  Tendsto (E₀ U) atTop (𝓝 0) ∧
  Tendsto (fun n => |((l n : ℝ) ^ 2)| * E₀ U n) atTop (𝓝 0) ∧
  ∃ (W : ℕ → Set E4) (χ : ℕ → E4 → E4) (𝒯 : ℕ → E4 → Quat ≃ₗᵢ[ℝ] Quat),
    (∀ n, IsOpen (W n) ∧ W n ⊆ U ∧ V ⊆ W n ∧
      (∀ z ∈ W n, ContDiffAt ℝ 1 (χ n) z ∧
        (fderiv ℝ (χ n) z).IsInvertible ∧ 𝒯 n z 1 = 1) ∧
      (∀ u, ContinuousOn (fun z => 𝒯 n z u) (W n)) ∧
      (∀ᵐ z ∂volume.restrict (W n), w n z = 𝒯 n z (raw (idx n) (χ n z)))) ∧
    (∀ᶠ n in atTop, ∀ z ∈ W n, ‖g (idx n) (χ n z)‖ ≤ 2) ∧
    (∀ ρ : ℝ, 0 < ρ → ∃ H : Set Y, IsOpen H ∧ p ∈ H ∧
      ∀ᶠ n in atTop, ∀ x : X, ι x ∈ H →
        ∃ z ∈ Metric.closedBall x₀ ρ, z ∈ W n ∧ π n x = χ n z)) →
      ∃ (v : ℕ → ℕ) (c : E4) (O : Set E4) (W : ℕ → E4 → Quat)
        (B : Fin 4 → E4 → Quat) (T A : Fin 4 → ℕ → E4 → Quat),
        StrictMono v ∧ IsOpen O ∧ c ∈ O ∧
        (∀ i, StrongReadAt 3 c (fun n z => ((l (v n) : ℝ) ^ 2) • T i n z) ∧
          StrongReadAt 3 c (fun n z => ((l (v n) : ℝ) ^ 2) • A i n z)) ∧
        (∀ᶠ n in atTop, ContDiffOn ℝ 1 (W n) O ∧
          ∀ z ∈ O, ‖W n z‖ ≤ 2 ∧ ∀ i,
            fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ)) =
              T i n z - B i z * W n z + W n z * (B i z + A i n z)) ∧
        (∀ ρ : ℝ, 0 < ρ → ∃ U : Set Y, IsOpen U ∧ p ∈ U ∧
          ∀ᶠ n in atTop, ∀ x : X, ι x ∈ U →
            ∃ z ∈ Metric.closedBall c ρ, f (v n) x = (W n z).re) := by
  intro I raw
  obtain ⟨g, hg⟩ := the_one_physical_read_in_every_regular_lift_needs_no_lower_bound I raw
  refine ⟨g, hg, ?_⟩
  intro X Y _ ι l idx π p f split U x₀ R₀ ε G ρ B D₁ b coord r' a w
    normal Z C A d D J E₀ g₀ V μ h
  obtain ⟨hU, hx, hUB, hR₀, hbox, hε, hG, hpos, hρ, hB, hG₀, hρ₀,
    hflat, hC, hD₁, hphys, hρpos, hCc, hre, hsmall, hscaled, W, χ, 𝒯, hw, hb, hobs⟩ := h
  let t := fun n => (l n : ℝ) ^ 2
  let Y₀ := fun (_ : ℕ) (_ : E4) => (1 : Quat)
  -- The global upper bound includes the finite initial segment.
  obtain ⟨K, hK⟩ := hsmall.bddAbove_range
  have hbound : ∀ n, E₀ U n ≤ max 0 K := by
    intro n
    exact (hK (Set.mem_range_self n)).trans (le_max_right _ _)
  -- Supply both physical tests unchanged. Only the transition equation
  -- is new, since C and A are two orders of the same family.
  obtain ⟨σ, δ, T, F, hσ, hδ, hδU, hread, _, hF⟩ :=
    one_physical_gauge_reads_both_scales_on_the_very_same_window
      split U x₀ hU hx hUB R₀ hR₀ hbox ε hε G ρ B hG hpos hρ hB hG₀ hρ₀
      hflat C b coord hC r' Y₀ A a w (fun n => by
        obtain ⟨hr, ha, hasd, hc, hlp, htests⟩ := hphys n
        obtain ⟨hdiff, hunit, htransition⟩ := unitTransition U C n
        exact ⟨hdiff, hunit, hr, ha, hasd, hc, hlp, htests,
          fun i z _ => htransition i z⟩)
      hρpos hCc hre (max 0 K) (le_max_left _ _) hbound t
      (Or.inr ⟨hsmall, hscaled⟩)
  let O := Metric.ball x₀ δ
  have hO : IsOpen O := Metric.isOpen_ball
  have hxO : x₀ ∈ O := Metric.mem_ball_self hδ
  have hV : IsOpen V := (puncturedMeasure split U hU).1
  have hμ : volume.restrict V = volume.restrict U :=
    (puncturedMeasure split U hU).2
  have hpoint (n : ℕ) :
      ∀ z ∈ O ∩ W (σ n),
        (g (idx (σ n)) (χ (σ n) z)).re = (F n z).re ∧
        ‖g (idx (σ n)) (χ (σ n) z)‖ = ‖F n z‖ := by
    obtain ⟨hW, _, _, hχ, hA, hae⟩ := hw (σ n)
    exact readOnOverlap (raw (idx (σ n))) (g (idx (σ n))) (hg (idx (σ n))).2
      O (W (σ n)) hO hW (χ (σ n)) (𝒯 (σ n)) hχ hA (w (σ n)) (F n)
      hae (hF n).1 (hF n).2.1.continuousOn
  have hnorm : ∀ᶠ n in atTop, ∀ z ∈ O, ‖F n z‖ ≤ 2 := by
    filter_upwards [hσ.tendsto_atTop.eventually hb] with n hn
    exact normOnBall U V O (W (σ n)) hO hδU hV (hw (σ n)).2.2.1 hμ
      (F n) (w (σ n)) (fun z => g (idx (σ n)) (χ (σ n) z))
      (hF n).2.1.continuousOn (hF n).1 (fun z hz => (hpoint n z hz).2) hn
  -- Reindex the given difference, retaining exactly the same σ as for
  -- the residuals T and the continuous representatives F.
  let A₁ := fun (i : Fin 4) n => D₁ i (σ n)
  have hdiff (i : Fin 4) :
      StrongReadAt 3 x₀ (fun n z => t (σ n) • A₁ i n z) :=
    reindexRead (hD₁ i) σ (Or.inr hσ.tendsto_atTop)
  refine ⟨σ, x₀, O, F, B, T, A₁, hσ, hO, hxO, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(hread i).2, hdiff i⟩
  · filter_upwards [hnorm] with n hn
    refine ⟨(hF n).2.1, ?_⟩
    intro z hz
    exact ⟨hn z hz, fun i => (hF n).2.2 i z hz⟩
  · exact liftObservation X Y ι (fun n => g (idx n)) π p x₀ δ hδ W χ F σ hσ
      (fun n z hz => (hpoint n z hz).1) hobs

private theorem checkedExpected :
  ∀ (I : Type) (raw : I → E4 → Quat),
  ∃ g : I → E4 → Quat, (∀ n : I,
      (∀ U : Set E4, IsOpen U → ∀ f : E4 → Quat, ContinuousOn f U →
        (f =ᵐ[volume.restrict U] raw n) → EqOn (g n) f U) ∧
      ∀ (U : Set E4) (χ : E4 → E4) (A : E4 → Quat ≃ₗᵢ[ℝ] Quat)
        (F Y : E4 → Quat), IsOpen U →
        (∀ z ∈ U, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
        (∀ u : Quat, ContinuousOn (fun z => A z u) U) →
        ContinuousOn F U → ContinuousOn Y U →
        (∀ z ∈ U, ‖Y z‖ = 1) →
        (∀ᵐ z ∂volume.restrict U,
          F z = A z (raw n (χ z)) * (Y z)⁻¹) →
        ContinuousOn (g n ∘ χ) U ∧
        ContinuousOn (g n) (χ '' U) ∧
        (g n =ᵐ[volume.restrict (χ '' U)] raw n) ∧
        ∀ z ∈ U,
          A z (g n (χ z)) = F z * Y z ∧
          ‖g n (χ z)‖ = ‖F z‖ ∧
          (F z ≠ 0 →
            (‖F z‖⁻¹ • F z) * Y z =
              ‖A z (g n (χ z))‖⁻¹ • A z (g n (χ z)))) ∧
  ∀ (X Y : Type) [MetricSpace Y] (ι : X → Y) (l : ℕ → ℕ)
      (idx : ℕ → I) (π : ℕ → X → E4) (p : Y),
  let f := fun n x => (g (idx n) (π n x)).re
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
    (U : Set E4) (x₀ : E4) (R₀ ε : ℝ)
    (G : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ)
    (D₁ : Fin 4 → ℕ → E4 → Quaternion ℝ)
    (_b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (_coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (r' : ℕ → Fin 4 → E4 → Quaternion ℝ)
    (a : ℕ → Fin 4 → Fin 4 → E4 → Quaternion ℝ)
    (w : ℕ → E4 → Quaternion ℝ),
  let normal := fun x : E4 => (WithLp.ofLp (split x)).2
  let Z := {x : E4 | normal x = 0}
  let C := fun i n z => B i z + D₁ i n z
  let A := fun n i => C i n
  let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ)
    (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
  let D := fun (C E : Fin 4 → E4 → Quaternion ℝ)
    (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
      d i v x + E i x * v x - v x * C i x
  let J := fun (z : Fin 4 → Fin 4 → E4 → Quaternion ℝ)
    (C : Fin 4 → E4 → Quaternion ℝ)
    (x : E4) (i j : Fin 4) =>
      z i j x - z j i x + C i x * C j x - C j x * C i x
  let E₀ := fun (W : Set E4) n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
  let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
  let V := U \ Z
  let μ := volume.restrict V
  (IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ball ∧ 0 < R₀ ∧
  Metric.closedBall x₀ R₀ ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
  |ε| = 1 ∧
  ContDiffOn ℝ ∞ G U ∧ (∀ x ∈ U, (G x).PosDef) ∧
  ContDiffOn ℝ ∞ ρ U ∧ (∀ i, ContDiffOn ℝ ∞ (B i) U) ∧
  G x₀ = 1 ∧ ρ x₀ = 1 ∧
  (∀ x ∈ U, ∀ i j, J (fun i j => d i (B j)) B x i j = 0) ∧
  (∀ j, StrongReadAt 3 x₀ (C j)) ∧
  (∀ i, StrongReadAt 3 x₀ (fun n z => ((l n : ℝ) ^ 2) • D₁ i n z)) ∧
  (∀ n,
        (∀ i, MemLp (r' n i) 2 (volume.restrict U)) ∧
        (∀ O : Set E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
          ∀ i j, MemLp (a n i j) 2 (volume.restrict O) ∧
            weakSixLocalDirection O (A n j) (a n i j) i) ∧
        (∀ᵐ x ∂μ, ∀ k : Fin 3,
          J (a n) (A n) x (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
            ε • (∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q •
              J (a n) (A n) x (pairFirst q) (pairSecond q)) = 0) ∧
        (∀ i, ContinuousOn (A n i) V) ∧
        MemLp (w n) 2 μ ∧
        (∀ φ : E4 → Quaternion ℝ,
          ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
          (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
            (∫ x, ⟪w n x, D (A n) B i φ x⟫_ℝ ∂μ) = 0) ∧
          (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, D (A n) B j φ x⟫_ℝ ∂μ) = 0)) ∧
    (∀ x ∈ U, 0 < ρ x) ∧
    (∀ n i, ContinuousOn (C i n) U) ∧
    (∀ n i z, z ∈ U → (B i z).re = 0 ∧ (C i n z).re = 0) ∧
  Tendsto (E₀ U) atTop (𝓝 0) ∧
  Tendsto (fun n => |((l n : ℝ) ^ 2)| * E₀ U n) atTop (𝓝 0) ∧
  ∃ (W : ℕ → Set E4) (χ : ℕ → E4 → E4) (𝒯 : ℕ → E4 → Quat ≃ₗᵢ[ℝ] Quat),
    (∀ n, IsOpen (W n) ∧ W n ⊆ U ∧ V ⊆ W n ∧
      (∀ z ∈ W n, ContDiffAt ℝ 1 (χ n) z ∧
        (fderiv ℝ (χ n) z).IsInvertible ∧ 𝒯 n z 1 = 1) ∧
      (∀ u, ContinuousOn (fun z => 𝒯 n z u) (W n)) ∧
      (∀ᵐ z ∂volume.restrict (W n), w n z = 𝒯 n z (raw (idx n) (χ n z)))) ∧
    (∀ᶠ n in atTop, ∀ z ∈ W n, ‖g (idx n) (χ n z)‖ ≤ 2) ∧
    (∀ ρ : ℝ, 0 < ρ → ∃ H : Set Y, IsOpen H ∧ p ∈ H ∧
      ∀ᶠ n in atTop, ∀ x : X, ι x ∈ H →
        ∃ z ∈ Metric.closedBall x₀ ρ, z ∈ W n ∧ π n x = χ n z)) →
      ∃ (v : ℕ → ℕ) (c : E4) (O : Set E4) (W : ℕ → E4 → Quat)
        (B : Fin 4 → E4 → Quat) (T A : Fin 4 → ℕ → E4 → Quat),
        StrictMono v ∧ IsOpen O ∧ c ∈ O ∧
        (∀ i, StrongReadAt 3 c (fun n z => ((l (v n) : ℝ) ^ 2) • T i n z) ∧
          StrongReadAt 3 c (fun n z => ((l (v n) : ℝ) ^ 2) • A i n z)) ∧
        (∀ᶠ n in atTop, ContDiffOn ℝ 1 (W n) O ∧
          ∀ z ∈ O, ‖W n z‖ ≤ 2 ∧ ∀ i,
            fderiv ℝ (W n) z (EuclideanSpace.single i (1 : ℝ)) =
              T i n z - B i z * W n z + W n z * (B i z + A i n z)) ∧
        (∀ ρ : ℝ, 0 < ρ → ∃ U : Set Y, IsOpen U ∧ p ∈ U ∧
          ∀ᶠ n in atTop, ∀ x : X, ι x ∈ U →
            ∃ z ∈ Metric.closedBall c ρ, f (v n) x = (W n z).re) := one_physical_representative_tests_all_moving_windows_before_continuity

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalRepresentativeTestsAllMovingWindowsBeforeContinuity
