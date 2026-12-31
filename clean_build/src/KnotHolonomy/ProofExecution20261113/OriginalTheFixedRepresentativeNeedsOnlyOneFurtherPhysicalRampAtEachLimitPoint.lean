import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalRepresentativeTestsAllMovingWindowsBeforeContinuity
import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalGaugeReadsBothScalesOnTheVerySameWindow
import KnotHolonomy.ProofExecution20261113.OriginalStrongMovingRowsAlreadyFixBothSignsForEveryUnit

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
open OriginalStrongMovingRowsAlreadyFixBothSignsForEveryUnit
open private puncturedMeasure from
  KnotHolonomy.ProofExecution20261113.OriginalBoundedPhysicalRowsSelectOneStrongGaugeWithoutASmallnessHypothesis
open private reindexRead from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames
open private unitTransition from
  KnotHolonomy.ProofExecution20261113.OriginalTheRawMovingPhysicalPairSuppliesTheActualSubsequenceWindow
open private readOnOverlap normOnBall liftObservation from
  KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalRepresentativeTestsAllMovingWindowsBeforeContinuity

namespace KnotHolonomy.ProofExecution20261113.OriginalTheFixedRepresentativeNeedsOnlyOneFurtherPhysicalRampAtEachLimitPoint

/-- Recover the gauge along the supplied window with the original pointwise reader. -/
private theorem recoverWindow :
∀ (I : Type) (raw g : I → E4 → Quat), (∀ n : I,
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
              ‖A z (g n (χ z))‖⁻¹ • A z (g n (χ z)))) →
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
  intro I raw g hg X Y _ ι l idx π p f split U x₀ R₀ ε G ρ B D₁ b coord r' a w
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

theorem the_fixed_representative_needs_only_one_further_physical_ramp_at_each_limit_point :
∀ (raw g : Bool → (ℕ × ℕ) → E4 → Quat), (∀ e n,
      (∀ U : Set E4, IsOpen U → ∀ f : E4 → Quat, ContinuousOn f U →
        (f =ᵐ[volume.restrict U] raw e n) → EqOn (g e n) f U) ∧
      ∀ (U : Set E4) (χ : E4 → E4) (A : E4 → Quat ≃ₗᵢ[ℝ] Quat)
        (F Y : E4 → Quat), IsOpen U →
        (∀ z ∈ U, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
        (∀ u : Quat, ContinuousOn (fun z => A z u) U) →
        ContinuousOn F U → ContinuousOn Y U →
        (∀ z ∈ U, ‖Y z‖ = 1) →
        (∀ᵐ z ∂volume.restrict U,
          F z = A z (raw e n (χ z)) * (Y z)⁻¹) →
        ContinuousOn (g e n ∘ χ) U ∧
        ContinuousOn (g e n) (χ '' U) ∧
        (g e n =ᵐ[volume.restrict (χ '' U)] raw e n) ∧
        ∀ z ∈ U,
          A z (g e n (χ z)) = F z * Y z ∧
          ‖g e n (χ z)‖ = ‖F z‖ ∧
          (F z ≠ 0 →
            (‖F z‖⁻¹ • F z) * Y z =
              ‖A z (g e n (χ z))‖⁻¹ • A z (g e n (χ z)))) →
    ∀ (X Y : Bool → Type) [∀ e, TopologicalSpace (X e)] [∀ e, PreconnectedSpace (X e)]
      [∀ e, MetricSpace (Y e)] [∀ e, CompactSpace (Y e)]
      (ι : ∀ e, X e → Y e), (∀ e, Continuous (ι e)) →
    ∀ L : ℕ → ℕ, (∀ n, 0 < L n) → Tendsto L atTop atTop →
    ∀ (idx : ℕ → ℕ × ℕ) (π : ∀ e, ℕ → ℕ → X e → E4),
    let w := fun e n d x => g e (idx n) (π e n d x)
    (∀ e : Bool,
    (∀ n d : ℕ, d + 1 < L n →
      ∃ x y : X e, (w e n d x).re = (w e n (d + 1) y).re) ∧
    (∀ d : ℕ → ℕ, (∀ n, d n < L n) → ∀ p ∈ closure (Set.range (ι e)),
      (∀ s : ℕ → ℕ, StrictMono s →
        ∃ r : ℕ → ℕ, StrictMono r ∧
        let s' := s ∘ r
        ∃ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
            (U : Set E4) (x₀ : E4) (R₀ ε : ℝ)
            (G : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ)
            (D₁ : Fin 4 → ℕ → E4 → Quaternion ℝ)
            (_b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
            (_coord : (Fin 2 × Fin 2) ≃ Fin 4)
            (r' : ℕ → Fin 4 → E4 → Quaternion ℝ)
            (a : ℕ → Fin 4 → Fin 4 → E4 → Quaternion ℝ)
            (w₀ : ℕ → E4 → Quaternion ℝ),
          let normal := fun x : E4 => (WithLp.ofLp (split x)).2
          let Z := {x : E4 | normal x = 0}
          let C := fun i n z => B i z + D₁ i n z
          let A := fun n i => C i n
          let d₀ := fun (i : Fin 4) (v : E4 → Quaternion ℝ)
            (x : E4) =>
              fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
          let D := fun (C E : Fin 4 → E4 → Quaternion ℝ)
            (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
              d₀ i v x + E i x * v x - v x * C i x
          let J := fun (z : Fin 4 → Fin 4 → E4 → Quaternion ℝ)
            (C : Fin 4 → E4 → Quaternion ℝ)
            (x : E4) (i j : Fin 4) =>
              z i j x - z j i x + C i x * C j x - C j x * C i x
          let E₀ := fun (W : Set E4) n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
          let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
          let V := U \ Z
          let μ := volume.restrict V
          IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ball ∧ 0 < R₀ ∧
          Metric.closedBall x₀ R₀ ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
          |ε| = 1 ∧
          ContDiffOn ℝ ∞ G U ∧ (∀ x ∈ U, (G x).PosDef) ∧
          ContDiffOn ℝ ∞ ρ U ∧ (∀ i, ContDiffOn ℝ ∞ (B i) U) ∧
          G x₀ = 1 ∧ ρ x₀ = 1 ∧
          (∀ x ∈ U, ∀ i j, J (fun i j => d₀ i (B j)) B x i j = 0) ∧
          (∀ j, StrongReadAt 3 x₀ (C j)) ∧
          (∀ i, StrongReadAt 3 x₀ (fun n z => ((L (s' n) : ℝ) ^ 2) • D₁ i n z)) ∧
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
                MemLp (w₀ n) 2 μ ∧
                (∀ φ : E4 → Quaternion ℝ,
                  ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
                  (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
                    (∫ x, ⟪w₀ n x, D (A n) B i φ x⟫_ℝ ∂μ) = 0) ∧
                  (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, D (A n) B j φ x⟫_ℝ ∂μ) = 0)) ∧
            (∀ x ∈ U, 0 < ρ x) ∧
            (∀ n i, ContinuousOn (C i n) U) ∧
            (∀ n i z, z ∈ U → (B i z).re = 0 ∧ (C i n z).re = 0) ∧
          Tendsto (E₀ U) atTop (𝓝 0) ∧
          Tendsto (fun n => |((L (s' n) : ℝ) ^ 2)| * E₀ U n) atTop (𝓝 0) ∧
          ∃ (W : ℕ → Set E4) (χ : ℕ → E4 → E4) (𝒯 : ℕ → E4 → Quat ≃ₗᵢ[ℝ] Quat),
            (∀ n, IsOpen (W n) ∧ W n ⊆ U ∧ V ⊆ W n ∧
              (∀ z ∈ W n, ContDiffAt ℝ 1 (χ n) z ∧
                (fderiv ℝ (χ n) z).IsInvertible ∧ 𝒯 n z 1 = 1) ∧
              (∀ u, ContinuousOn (fun z => 𝒯 n z u) (W n)) ∧
              (∀ᵐ z ∂volume.restrict (W n), w₀ n z = 𝒯 n z (raw e (idx (s' n)) (χ n z)))) ∧
            (∀ᶠ n in atTop, ∀ z ∈ W n, ‖g e (idx (s' n)) (χ n z)‖ ≤ 2) ∧
            (∀ ρ : ℝ, 0 < ρ → ∃ H : Set (Y e), IsOpen H ∧ p ∈ H ∧
              ∀ᶠ n in atTop, ∀ x : X e, ι e x ∈ H →
                ∃ z ∈ Metric.closedBall x₀ ρ, z ∈ W n ∧ π e (s' n) (d (s' n)) x = χ n z))) ∧
    (∀ᶠ n in atTop, ∀ d : ℕ, d < L n → ∀ x : X e,
      1 / 2 ≤ ‖w e n d x‖ ∧ ‖w e n d x‖ ≤ 2)) →
    ∃ (σ : ℕ → ℕ) (ε : Bool → ℝ), StrictMono σ ∧
      (∀ e, ε e = 1 ∨ ε e = -1) ∧
      ∀ i e (d : ℕ), d < L (σ i) → ∀ x : X e, ∀ q : ℝ, q ∈ Icc 0 1 →
        let V : Quat := (1 - q) • (ε e • w e (σ i) d x) + q • (1 : Quat)
        5 / 32 ≤ ‖V‖ ^ 2 ∧ ‖V‖ ≤ 2 := by
  intro raw g hg X Y _ _ _ _ ι hi L hL hlim idx π w hends
  let K := fun e => closure (Set.range (ι e))
  let Y₀ : Bool → Type := fun e => ↥(K e)
  let : ∀ e, CompactSpace (Y₀ e) := fun e =>
    isCompact_iff_compactSpace.mp (show IsClosed (K e) from isClosed_closure).isCompact
  let j : ∀ e, X e → Y₀ e := fun e x =>
    ⟨ι e x, subset_closure (Set.mem_range_self x)⟩
  have hj : ∀ e, Continuous (j e) := fun e =>
    (hi e).subtype_mk (fun x => subset_closure (Set.mem_range_self x))
  refine strong_moving_rows_already_fix_both_signs_for_every_unit
    X Y₀ j hj L hL hlim w ?_
  intro e
  obtain ⟨hadj, hread, hnorm⟩ := hends e
  refine ⟨hadj, ?_, hnorm⟩
  intro d hd p s hs
  obtain ⟨r, hr, hdata⟩ := hread d hd p.val p.property s hs
  let s' := s ∘ r
  obtain ⟨split, U, x₀, R₀, ε, G, ρ, B, D₁, b, coord, r', a, w₀, hphys⟩ := hdata
  obtain ⟨σ, c, O, F, B₀, T, A, hσ, hO, hc, hstrong, heq, hobs⟩ :=
    recoverWindow (ℕ × ℕ) (raw e) (g e) (hg e) (X e) (Y e) (ι e)
      (L ∘ s') (idx ∘ s') (fun n => π e (s' n) (d (s' n))) p.val
      split U x₀ R₀ ε G ρ B D₁ b coord r' a w₀ hphys
  refine ⟨r ∘ σ, c, O, F, B₀, T, A, hr.comp hσ, hO, hc, hstrong, heq, ?_⟩
  intro η hη
  obtain ⟨H, hH, hp, hlift⟩ := hobs η hη
  exact ⟨Subtype.val ⁻¹' H, hH.preimage continuous_subtype_val, hp, hlift⟩

private theorem checkedExpected :
  ∀ (raw g : Bool → (ℕ × ℕ) → E4 → Quat), (∀ e n,
      (∀ U : Set E4, IsOpen U → ∀ f : E4 → Quat, ContinuousOn f U →
        (f =ᵐ[volume.restrict U] raw e n) → EqOn (g e n) f U) ∧
      ∀ (U : Set E4) (χ : E4 → E4) (A : E4 → Quat ≃ₗᵢ[ℝ] Quat)
        (F Y : E4 → Quat), IsOpen U →
        (∀ z ∈ U, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
        (∀ u : Quat, ContinuousOn (fun z => A z u) U) →
        ContinuousOn F U → ContinuousOn Y U →
        (∀ z ∈ U, ‖Y z‖ = 1) →
        (∀ᵐ z ∂volume.restrict U,
          F z = A z (raw e n (χ z)) * (Y z)⁻¹) →
        ContinuousOn (g e n ∘ χ) U ∧
        ContinuousOn (g e n) (χ '' U) ∧
        (g e n =ᵐ[volume.restrict (χ '' U)] raw e n) ∧
        ∀ z ∈ U,
          A z (g e n (χ z)) = F z * Y z ∧
          ‖g e n (χ z)‖ = ‖F z‖ ∧
          (F z ≠ 0 →
            (‖F z‖⁻¹ • F z) * Y z =
              ‖A z (g e n (χ z))‖⁻¹ • A z (g e n (χ z)))) →
    ∀ (X Y : Bool → Type) [∀ e, TopologicalSpace (X e)] [∀ e, PreconnectedSpace (X e)]
      [∀ e, MetricSpace (Y e)] [∀ e, CompactSpace (Y e)]
      (ι : ∀ e, X e → Y e), (∀ e, Continuous (ι e)) →
    ∀ L : ℕ → ℕ, (∀ n, 0 < L n) → Tendsto L atTop atTop →
    ∀ (idx : ℕ → ℕ × ℕ) (π : ∀ e, ℕ → ℕ → X e → E4),
    let w := fun e n d x => g e (idx n) (π e n d x)
    (∀ e : Bool,
    (∀ n d : ℕ, d + 1 < L n →
      ∃ x y : X e, (w e n d x).re = (w e n (d + 1) y).re) ∧
    (∀ d : ℕ → ℕ, (∀ n, d n < L n) → ∀ p ∈ closure (Set.range (ι e)),
      (∀ s : ℕ → ℕ, StrictMono s →
        ∃ r : ℕ → ℕ, StrictMono r ∧
        let s' := s ∘ r
        ∃ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
            (U : Set E4) (x₀ : E4) (R₀ ε : ℝ)
            (G : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ)
            (D₁ : Fin 4 → ℕ → E4 → Quaternion ℝ)
            (_b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
            (_coord : (Fin 2 × Fin 2) ≃ Fin 4)
            (r' : ℕ → Fin 4 → E4 → Quaternion ℝ)
            (a : ℕ → Fin 4 → Fin 4 → E4 → Quaternion ℝ)
            (w₀ : ℕ → E4 → Quaternion ℝ),
          let normal := fun x : E4 => (WithLp.ofLp (split x)).2
          let Z := {x : E4 | normal x = 0}
          let C := fun i n z => B i z + D₁ i n z
          let A := fun n i => C i n
          let d₀ := fun (i : Fin 4) (v : E4 → Quaternion ℝ)
            (x : E4) =>
              fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
          let D := fun (C E : Fin 4 → E4 → Quaternion ℝ)
            (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
              d₀ i v x + E i x * v x - v x * C i x
          let J := fun (z : Fin 4 → Fin 4 → E4 → Quaternion ℝ)
            (C : Fin 4 → E4 → Quaternion ℝ)
            (x : E4) (i j : Fin 4) =>
              z i j x - z j i x + C i x * C j x - C j x * C i x
          let E₀ := fun (W : Set E4) n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
          let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
          let V := U \ Z
          let μ := volume.restrict V
          IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ball ∧ 0 < R₀ ∧
          Metric.closedBall x₀ R₀ ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
          |ε| = 1 ∧
          ContDiffOn ℝ ∞ G U ∧ (∀ x ∈ U, (G x).PosDef) ∧
          ContDiffOn ℝ ∞ ρ U ∧ (∀ i, ContDiffOn ℝ ∞ (B i) U) ∧
          G x₀ = 1 ∧ ρ x₀ = 1 ∧
          (∀ x ∈ U, ∀ i j, J (fun i j => d₀ i (B j)) B x i j = 0) ∧
          (∀ j, StrongReadAt 3 x₀ (C j)) ∧
          (∀ i, StrongReadAt 3 x₀ (fun n z => ((L (s' n) : ℝ) ^ 2) • D₁ i n z)) ∧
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
                MemLp (w₀ n) 2 μ ∧
                (∀ φ : E4 → Quaternion ℝ,
                  ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
                  (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
                    (∫ x, ⟪w₀ n x, D (A n) B i φ x⟫_ℝ ∂μ) = 0) ∧
                  (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, D (A n) B j φ x⟫_ℝ ∂μ) = 0)) ∧
            (∀ x ∈ U, 0 < ρ x) ∧
            (∀ n i, ContinuousOn (C i n) U) ∧
            (∀ n i z, z ∈ U → (B i z).re = 0 ∧ (C i n z).re = 0) ∧
          Tendsto (E₀ U) atTop (𝓝 0) ∧
          Tendsto (fun n => |((L (s' n) : ℝ) ^ 2)| * E₀ U n) atTop (𝓝 0) ∧
          ∃ (W : ℕ → Set E4) (χ : ℕ → E4 → E4) (𝒯 : ℕ → E4 → Quat ≃ₗᵢ[ℝ] Quat),
            (∀ n, IsOpen (W n) ∧ W n ⊆ U ∧ V ⊆ W n ∧
              (∀ z ∈ W n, ContDiffAt ℝ 1 (χ n) z ∧
                (fderiv ℝ (χ n) z).IsInvertible ∧ 𝒯 n z 1 = 1) ∧
              (∀ u, ContinuousOn (fun z => 𝒯 n z u) (W n)) ∧
              (∀ᵐ z ∂volume.restrict (W n), w₀ n z = 𝒯 n z (raw e (idx (s' n)) (χ n z)))) ∧
            (∀ᶠ n in atTop, ∀ z ∈ W n, ‖g e (idx (s' n)) (χ n z)‖ ≤ 2) ∧
            (∀ ρ : ℝ, 0 < ρ → ∃ H : Set (Y e), IsOpen H ∧ p ∈ H ∧
              ∀ᶠ n in atTop, ∀ x : X e, ι e x ∈ H →
                ∃ z ∈ Metric.closedBall x₀ ρ, z ∈ W n ∧ π e (s' n) (d (s' n)) x = χ n z))) ∧
    (∀ᶠ n in atTop, ∀ d : ℕ, d < L n → ∀ x : X e,
      1 / 2 ≤ ‖w e n d x‖ ∧ ‖w e n d x‖ ≤ 2)) →
    ∃ (σ : ℕ → ℕ) (ε : Bool → ℝ), StrictMono σ ∧
      (∀ e, ε e = 1 ∨ ε e = -1) ∧
      ∀ i e (d : ℕ), d < L (σ i) → ∀ x : X e, ∀ q : ℝ, q ∈ Icc 0 1 →
        let V : Quat := (1 - q) • (ε e • w e (σ i) d x) + q • (1 : Quat)
        5 / 32 ≤ ‖V‖ ^ 2 ∧ ‖V‖ ≤ 2 := the_fixed_representative_needs_only_one_further_physical_ramp_at_each_limit_point

end KnotHolonomy.ProofExecution20261113.OriginalTheFixedRepresentativeNeedsOnlyOneFurtherPhysicalRampAtEachLimitPoint
