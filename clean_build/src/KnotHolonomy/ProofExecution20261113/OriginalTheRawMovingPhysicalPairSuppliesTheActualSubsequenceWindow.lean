import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalGaugeReadsBothScalesOnTheVerySameWindow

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheRawMovingPhysicalPairSuppliesTheActualSubsequenceWindow

open private puncturedMeasure from
  KnotHolonomy.ProofExecution20261113.OriginalBoundedPhysicalRowsSelectOneStrongGaugeWithoutASmallnessHypothesis
open private reindexRead from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames

/-- A unit transition keeps the actual rows in their original order. -/
private theorem unitTransition
    (U : Set E4) (C : Fin 4 → ℕ → E4 → Quat) (n : ℕ) :
    let Y := fun _ : E4 => (1 : Quat)
    ContDiffOn ℝ 1 Y U ∧ (∀ x ∈ U, ‖Y x‖ = 1) ∧
      ∀ i x, fderiv ℝ Y x (EuclideanSpace.single i (1 : ℝ)) +
        C i n x * Y x = Y x * C i n x := by
  intro Y
  refine ⟨contDiff_const.contDiffOn, fun _ _ => norm_one, ?_⟩
  intro i x
  simp [Y]

/-- Agreement is pointwise on the open intersection, where the raw field
itself is continuous. This is needed at the specific points chosen by the
observations, which need not avoid any further exceptional set. -/
private theorem offAxisAgreement
    (O V : Set E4) (hO : IsOpen O) (hV : IsOpen V)
    (F w : E4 → Quat)
    (hf : ContinuousOn F O)
    (hw : ContinuousOn w V)
    (hae : F =ᵐ[volume.restrict O] w) :
    EqOn F w (O ∩ V) := by
  have hle : (volume : Measure E4).restrict (O ∩ V) ≤ volume.restrict O :=
    Measure.restrict_mono inter_subset_left le_rfl
  have hsmall : F =ᵐ[volume.restrict (O ∩ V)] w :=
    ae_mono hle hae
  exact Measure.eqOn_open_of_ae_eq (μ := (volume : Measure E4))
    hsmall (hO.inter hV) (hf.mono inter_subset_left) (hw.mono inter_subset_right)

/-- Only the continuous representative needs a value on the axis.
The norm bound there follows by identifying its continuous truncation. -/
private theorem boundThroughAxis
    (U V O : Set E4) (hO : IsOpen O) (hOU : O ⊆ U)
    (hμ : volume.restrict V = volume.restrict U)
    (F w : E4 → Quat)
    (hf : ContinuousOn F O)
    (hae : F =ᵐ[volume.restrict O] w)
    (hb : ∀ᵐ z ∂volume.restrict V, ‖w z‖ ≤ 2) :
    ∀ z ∈ O, ‖F z‖ ≤ 2 := by
  have hU : ∀ᵐ z ∂volume.restrict U, ‖w z‖ ≤ 2 := by
    rw [← hμ]
    exact hb
  have hle : (volume : Measure E4).restrict O ≤ volume.restrict U :=
    Measure.restrict_mono hOU le_rfl
  have hbound : ∀ᵐ z ∂volume.restrict O, ‖w z‖ ≤ 2 :=
    ae_mono hle hU
  have htrunc :
      (fun z => min ‖F z‖ 2) =ᵐ[volume.restrict O] (fun z => ‖F z‖) := by
    filter_upwards [hae, hbound] with z he hz
    rw [he]
    exact min_eq_left hz
  have heq : EqOn (fun z => min ‖F z‖ 2) (fun z => ‖F z‖) O :=
    Measure.eqOn_open_of_ae_eq (μ := (volume : Measure E4))
      htrunc hO (hf.norm.inf (continuousOn_const (c := (2 : ℝ)))) hf.norm
  intro z hz
  calc
    ‖F z‖ = min ‖F z‖ 2 := (heq hz).symm
    _ ≤ 2 := min_le_right _ _

/-- Shrink only the radius requested from the observation. Keep the
base point, the original map into the parameter space, and the selected
subsequence fixed as the radius varies. -/
private theorem transportObservation
    (X Y : Type) (ι : X → Y) [MetricSpace Y]
    (f : ℕ → X → ℝ) (p : Y)
    (x₀ : E4) (δ : ℝ) (hδ : 0 < δ)
    (V : Set E4) (w F : ℕ → E4 → Quat)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (heq : ∀ n, EqOn (F n) (w (σ n)) (Metric.ball x₀ δ ∩ V))
    (hobs : ∀ ρ : ℝ, 0 < ρ → ∃ H : Set Y, IsOpen H ∧ p ∈ H ∧
      ∀ᶠ n in atTop, ∀ x : X, ι x ∈ H →
        ∃ z ∈ Metric.closedBall x₀ ρ, z ∈ V ∧ f n x = (w n z).re) :
    ∀ ρ : ℝ, 0 < ρ → ∃ H : Set Y, IsOpen H ∧ p ∈ H ∧
      ∀ᶠ n in atTop, ∀ x : X, ι x ∈ H →
        ∃ z ∈ Metric.closedBall x₀ ρ, f (σ n) x = (F n z).re := by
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
  rw [heq n (show z ∈ Metric.ball x₀ δ ∩ V from ⟨hzO, hzV⟩)]
  exact hvalue

/-- On the fixed ball the representative has two distinct uses.
The equation and bound hold on the full ball, while the observations
are transported through the open intersection with V. -/
private theorem representativeWindow
    (X Y : Type) [MetricSpace Y] (ι : X → Y)
    (f : ℕ → X → ℝ) (p : Y)
    (U V : Set E4) (hV : IsOpen V)
    (hμ : volume.restrict V = volume.restrict U)
    (x₀ : E4) (δ : ℝ) (hδ : 0 < δ)
    (hδU : Metric.ball x₀ δ ⊆ U)
    (w : ℕ → E4 → Quat)
    (hw : ∀ n, ContinuousOn (w n) V)
    (hb : ∀ᶠ n in atTop, ∀ᵐ z ∂volume.restrict V, ‖w n z‖ ≤ 2)
    (hobs : ∀ ρ : ℝ, 0 < ρ → ∃ H : Set Y, IsOpen H ∧ p ∈ H ∧
      ∀ᶠ n in atTop, ∀ x : X, ι x ∈ H →
        ∃ z ∈ Metric.closedBall x₀ ρ, z ∈ V ∧ f n x = (w n z).re)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (B : Fin 4 → E4 → Quat)
    (D₁ T : Fin 4 → ℕ → E4 → Quat)
    (F : ℕ → E4 → Quat)
    (hF : ∀ n,
      F n =ᵐ[volume.restrict (Metric.ball x₀ δ)]
        (fun z => w (σ n) z * (1 : Quat)⁻¹) ∧
      ContDiffOn ℝ 1 (F n) (Metric.ball x₀ δ) ∧
      ∀ i z, z ∈ Metric.ball x₀ δ →
        fderiv ℝ (F n) z (EuclideanSpace.single i (1 : ℝ)) =
          T i n z - B i z * F n z + F n z * (B i z + D₁ i (σ n) z)) :
    (∀ᶠ n in atTop, ContDiffOn ℝ 1 (F n) (Metric.ball x₀ δ) ∧
      ∀ z ∈ Metric.ball x₀ δ, ‖F n z‖ ≤ 2 ∧ ∀ i,
        fderiv ℝ (F n) z (EuclideanSpace.single i (1 : ℝ)) =
          T i n z - B i z * F n z + F n z * (B i z + D₁ i (σ n) z)) ∧
    (∀ ρ : ℝ, 0 < ρ → ∃ H : Set Y, IsOpen H ∧ p ∈ H ∧
      ∀ᶠ n in atTop, ∀ x : X, ι x ∈ H →
        ∃ z ∈ Metric.closedBall x₀ ρ, f (σ n) x = (F n z).re) := by
  let O := Metric.ball x₀ δ
  have hO : IsOpen O := Metric.isOpen_ball
  have hrep (n : ℕ) : F n =ᵐ[volume.restrict O] w (σ n) := by
    filter_upwards [(hF n).1] with z hz
    change F n z = w (σ n) z * (1 : Quat)⁻¹ at hz
    simpa only [inv_one, mul_one] using hz
  have hcont (n : ℕ) : ContinuousOn (F n) O :=
    (hF n).2.1.continuousOn
  have heq (n : ℕ) : EqOn (F n) (w (σ n)) (O ∩ V) :=
    offAxisAgreement O V hO hV (F n) (w (σ n))
      (hcont n) (hw (σ n)) (hrep n)
  have hnorm : ∀ᶠ n in atTop, ∀ z ∈ O, ‖F n z‖ ≤ 2 := by
    filter_upwards [hσ.tendsto_atTop.eventually hb] with n hn
    exact boundThroughAxis U V O hO hδU hμ (F n) (w (σ n))
      (hcont n) (hrep n) hn
  constructor
  · filter_upwards [hnorm] with n hn
    refine ⟨(hF n).2.1, ?_⟩
    intro z hz
    refine ⟨hn z hz, ?_⟩
    intro i
    exact (hF n).2.2 i z hz
  · exact transportObservation X Y ι f p x₀ δ hδ V w F σ hσ heq hobs

theorem the_raw_moving_physical_pair_supplies_the_actual_subsequence_window :
∀ (X Y : Type) [MetricSpace Y] (ι : X → Y) (l : ℕ → ℕ)
      (f : ℕ → X → ℝ) (p : Y),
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
  (∀ n, ContinuousOn (w n) V) ∧
  (∀ᶠ n in atTop, ∀ᵐ z ∂μ, ‖w n z‖ ≤ 2) ∧
  (∀ ρ : ℝ, 0 < ρ → ∃ H : Set Y, IsOpen H ∧ p ∈ H ∧
    ∀ᶠ n in atTop, ∀ x : X, ι x ∈ H →
      ∃ z ∈ Metric.closedBall x₀ ρ, z ∈ V ∧ f n x = (w n z).re)) →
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
  intro X Y _ ι l f p split U x₀ R₀ ε G ρ B D₁ b coord r' a w
    normal Z C A d D J E₀ g₀ V μ h
  obtain ⟨hU, hx, hUB, hR₀, hbox, hε, hG, hpos, hρ, hB, hG₀, hρ₀,
    hflat, hC, hD₁, hphys, hρpos, hCc, hre, hsmall, hscaled, hw, hb, hobs⟩ := h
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
  have hwindow := representativeWindow X Y ι f p U V hV hμ
    x₀ δ hδ hδU w hw hb hobs σ hσ B D₁ T F hF
  -- Reindex the given difference, retaining exactly the same σ as for
  -- the residuals T and the continuous representatives F.
  let A₁ := fun (i : Fin 4) n => D₁ i (σ n)
  have hdiff (i : Fin 4) :
      StrongReadAt 3 x₀ (fun n z => t (σ n) • A₁ i n z) :=
    reindexRead (hD₁ i) σ (Or.inr hσ.tendsto_atTop)
  refine ⟨σ, x₀, O, F, B, T, A₁, hσ, hO, hxO, ?_, hwindow⟩
  intro i
  exact ⟨(hread i).2, hdiff i⟩

private theorem checkedExpected :
  ∀ (X Y : Type) [MetricSpace Y] (ι : X → Y) (l : ℕ → ℕ)
      (f : ℕ → X → ℝ) (p : Y),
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
  (∀ n, ContinuousOn (w n) V) ∧
  (∀ᶠ n in atTop, ∀ᵐ z ∂μ, ‖w n z‖ ≤ 2) ∧
  (∀ ρ : ℝ, 0 < ρ → ∃ H : Set Y, IsOpen H ∧ p ∈ H ∧
    ∀ᶠ n in atTop, ∀ x : X, ι x ∈ H →
      ∃ z ∈ Metric.closedBall x₀ ρ, z ∈ V ∧ f n x = (w n z).re)) →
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
            ∃ z ∈ Metric.closedBall c ρ, f (v n) x = (W n z).re) := the_raw_moving_physical_pair_supplies_the_actual_subsequence_window

end KnotHolonomy.ProofExecution20261113.OriginalTheRawMovingPhysicalPairSuppliesTheActualSubsequenceWindow
