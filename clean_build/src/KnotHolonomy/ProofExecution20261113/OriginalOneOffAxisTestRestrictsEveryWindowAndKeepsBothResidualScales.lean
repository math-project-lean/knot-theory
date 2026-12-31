import KnotHolonomy.ProofExecution20261113.OriginalAllThreeStrongRowsSupplyOneWindowForTheOffAxisTest
import KnotHolonomy.ProofExecution20261113.OriginalOneSequenceOfPhysicalFirstRowsGivesBothStrongResidualScales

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
open OriginalOneSequenceOfPhysicalFirstRowsGivesBothStrongResidualScales

namespace KnotHolonomy.ProofExecution20261113.OriginalOneOffAxisTestRestrictsEveryWindowAndKeepsBothResidualScales

open private restrictTest supportedIntegral from
  KnotHolonomy.ProofExecution20261113.OriginalAllThreeStrongRowsSupplyOneWindowForTheOffAxisTest

/-- Restrict both equations with the same test. For the weighted divergence
equation, only the test and its first derivative need to vanish outside
the support. No regularity of the coefficients on its complement is used. -/
private theorem restrictBothTests {S O : Set E4} (hso : S ⊆ O)
    (B : Fin 4 → E4 → Quaternion ℝ)
    (g₀ : Fin 4 → Fin 4 → E4 → ℝ)
    (r' : ℕ → Fin 4 → E4 → Quaternion ℝ)
    (A : ℕ → Fin 4 → E4 → Quaternion ℝ)
    (w : ℕ → E4 → Quaternion ℝ) :
  let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ)
    (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
  let D := fun (C E : Fin 4 → E4 → Quaternion ℝ)
    (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
      d i v x + E i x * v x - v x * C i x
  (∀ n, ∀ φ : E4 → Quaternion ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
          (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂(volume.restrict O)) +
            (∫ x, ⟪w n x, D (A n) B i φ x⟫_ℝ ∂(volume.restrict O)) = 0) ∧
          (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, D (A n) B j φ x⟫_ℝ ∂(volume.restrict O)) = 0) →
  ∀ n, ∀ φ : E4 → Quaternion ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
          (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂(volume.restrict S)) +
            (∫ x, ⟪w n x, D (A n) B i φ x⟫_ℝ ∂(volume.restrict S)) = 0) ∧
          (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, D (A n) B j φ x⟫_ℝ ∂(volume.restrict S)) = 0 := by
  intro d D htest
  have hfirst := restrictTest hso
    (fun i _ => B i) (fun i n => A n i) (fun i n => r' n i) w
    (fun n φ hφ hk hs => (htest n φ hφ hk hs).1)
  intro n φ hφ hk hs
  refine ⟨hfirst n φ hφ hk hs, ?_⟩
  let integrand := fun x : E4 =>
    ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, D (A n) B j φ x⟫_ℝ
  have hzero : ∀ x, x ∉ tsupport φ → integrand x = 0 := by
    intro x hx
    have hvalue : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hderiv : ∀ j, d j φ x = 0 := by
      intro j
      unfold d
      rw [fderiv_of_notMem_tsupport ℝ hx]
      rfl
    have hcov : ∀ j, D (A n) B j φ x = 0 := by
      intro j
      unfold D
      rw [hderiv j, hvalue, mul_zero, zero_mul, add_zero, sub_zero]
    unfold integrand
    refine Finset.sum_eq_zero fun i _ => ?_
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hcov j, inner_zero_right, mul_zero]
  exact (supportedIntegral hso hs integrand hzero).trans
    (htest n φ hφ hk (hs.trans hso)).2

/-- The comparison uses finiteness on the original set, since the real
projection of the extended norm is monotone only below infinity. -/
private theorem restrictResidual {W U : Set E4} (hWU : W ⊆ U)
    (r' : Fin 4 → E4 → Quaternion ℝ)
    (hmem : ∀ i, MemLp (r' i) 2 (volume.restrict U)) :
    (∀ i, MemLp (r' i) 2 (volume.restrict W)) ∧
    (∑ i, (eLpNorm (r' i) 2 (volume.restrict W)).toReal) ≤
      ∑ i, (eLpNorm (r' i) 2 (volume.restrict U)).toReal := by
  have hle : (volume : Measure E4).restrict W ≤ volume.restrict U :=
    Measure.restrict_mono hWU le_rfl
  refine ⟨fun i => (hmem i).mono_measure hle, ?_⟩
  refine Finset.sum_le_sum fun i _ => ?_
  exact ENNReal.toReal_mono (hmem i).eLpNorm_lt_top.ne
    (eLpNorm_mono_measure _ hle)

/-- Shrink the physical data before choosing a scale. The closure in the
weak first row condition lies inside the smaller off-axis set, and hence
already lies inside the old one. The residual norms use the entire window. -/
private theorem restrictPhysicalRows
    (U Z : Set E4) (ε : ℝ) (G : E4 → Gram) (ρ : E4 → ℝ)
    (B : Fin 4 → E4 → Quaternion ℝ)
    (C : Fin 4 → ℕ → E4 → Quaternion ℝ) :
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
  ∀ (r' : ℕ → Fin 4 → E4 → Quaternion ℝ)
      (Y : ℕ → E4 → Quaternion ℝ)
      (A : ℕ → Fin 4 → E4 → Quaternion ℝ)
      (a : ℕ → Fin 4 → Fin 4 → E4 → Quaternion ℝ)
      (w : ℕ → E4 → Quaternion ℝ),
    let E₀ := fun (W : Set E4) n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
    let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
    let Phys := fun (W : Set E4) =>
      let V := W \ Z
      let μ := volume.restrict V
      (∀ n, ContDiffOn ℝ 1 (Y n) W ∧ (∀ x ∈ W, ‖Y n x‖ = 1) ∧
        (∀ i, MemLp (r' n i) 2 (volume.restrict W)) ∧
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
          (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, D (A n) B j φ x⟫_ℝ ∂μ) = 0) ∧
        (∀ i x, x ∈ V → d i (Y n) x + C i n x * Y n x = Y n x * A n i x))
    Phys U →
    ∀ W : Set E4, W ⊆ U → Phys W ∧ ∀ n, E₀ W n ≤ E₀ U n := by
  intro d D J r' Y A a w E₀ g₀ Phys hphys W hWU
  have hsub : W \ Z ⊆ U \ Z := fun _ hx => ⟨hWU hx.1, hx.2⟩
  have hle : (volume : Measure E4).restrict (W \ Z) ≤ volume.restrict (U \ Z) :=
    Measure.restrict_mono hsub le_rfl
  have hres (n : ℕ) := restrictResidual hWU (r' n) (hphys n).2.2.1
  have htests := restrictBothTests hsub B g₀ r' A w
    (fun n => (hphys n).2.2.2.2.2.2.2.1)
  refine ⟨?_, fun n => (hres n).2⟩
  intro n
  obtain ⟨hY, hunit, _, hrows, hasd, hA, hw, _, hgauge⟩ := hphys n
  refine ⟨hY.mono hWU, fun x hx => hunit x (hWU hx), (hres n).1,
      ?_, ae_mono hle hasd, fun i => (hA i).mono hsub,
      hw.mono_measure hle, htests n, ?_⟩
  · intro O ho hc hcl
    exact hrows O ho hc (hcl.trans hsub)
  · intro i x hx
    exact hgauge i x (hsub hx)

theorem one_off_axis_test_restricts_every_window_and_keeps_both_residual_scales :
∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let normal := fun x : E4 => (WithLp.ofLp (split x)).2
  let Z := {x : E4 | normal x = 0}
  ∀ (U : Set E4) (x₀ : E4), IsOpen U → x₀ ∈ U → U ⊆ Ball →
    ∀ R₀ : ℝ, 0 < R₀ →
    Metric.closedBall x₀ R₀ ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
∀ (ε : ℝ), |ε| = 1 →
  ∀ (G : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ),
  ContDiffOn ℝ ∞ G U → (∀ x ∈ U, (G x).PosDef) →
  ContDiffOn ℝ ∞ ρ U → (∀ i, ContDiffOn ℝ ∞ (B i) U) →
  G x₀ = 1 → ρ x₀ = 1 →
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
  (∀ x ∈ U, ∀ i j, J (fun i j => d i (B j)) B x i j = 0) →
  ∀ (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
    (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (coord : (Fin 2 × Fin 2) ≃ Fin 4),
  (∀ j, StrongReadAt 3 x₀ (C j)) →
    ∀ (r' : ℕ → Fin 4 → E4 → Quaternion ℝ)
      (Y : ℕ → E4 → Quaternion ℝ)
      (A : ℕ → Fin 4 → E4 → Quaternion ℝ)
      (a : ℕ → Fin 4 → Fin 4 → E4 → Quaternion ℝ)
      (w : ℕ → E4 → Quaternion ℝ),
    let R := fun (i : Fin 4) (n : ℕ) (x : E4) => r' n i x * (Y n x)⁻¹
    let E₀ := fun (W : Set E4) n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
    let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
    let Phys := fun (W : Set E4) =>
      let V := W \ Z
      let μ := volume.restrict V
      (∀ n, ContDiffOn ℝ 1 (Y n) W ∧ (∀ x ∈ W, ‖Y n x‖ = 1) ∧
        (∀ i, MemLp (r' n i) 2 (volume.restrict W)) ∧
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
          (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, D (A n) B j φ x⟫_ℝ ∂μ) = 0) ∧
        (∀ i x, x ∈ V → d i (Y n) x + C i n x * Y n x = Y n x * A n i x))
    Phys U →
    (∀ W : Set E4, W ⊆ U → Phys W ∧ ∀ n, E₀ W n ≤ E₀ U n) ∧
    ∀ t : ℕ → ℝ, Tendsto (E₀ U) atTop (𝓝 0) →
    Tendsto (fun n => |t n| * E₀ U n) atTop (𝓝 0) →
    ∃ d₀ : ℝ, 0 < d₀ ∧ Metric.ball x₀ d₀ ⊆ U ∧
    ∃ T : Fin 4 → ℕ → E4 → Quaternion ℝ,
      (∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x₀ d₀), ∀ j, T j n z = R j n z) ∧
      (∀ j n, Continuous (T j n)) ∧
      (∀ j, StrongReadAt 3 x₀ (T j)) ∧
      ∀ j, StrongReadAt 3 x₀ (fun n z => t n • T j n z) := by
  intro split normal Z U x₀ hU hx hUB R₀ hR₀ hbox ε hε G ρ B hG hpos hρ hB hG₀ hρ₀
    d D J hflat C b coord hC r' Y A a w R E₀ g₀ Phys hphys
  have restrictAll : ∀ W : Set E4, W ⊆ U → Phys W ∧ ∀ n, E₀ W n ≤ E₀ U n :=
    restrictPhysicalRows U Z ε G ρ B C r' Y A a w hphys
  refine ⟨restrictAll, ?_⟩
  intro t hsmall hscaled
  obtain ⟨W, _, _, hWU, r, hr, _, hsub,
      _, _, _, _, _, _, _, _, _, _, _, solve⟩ :=
    one_sequence_of_physical_first_rows_gives_both_strong_residual_scales
      split U x₀ hU hx hUB R₀ hR₀ hbox ε hε G ρ B hG hpos hρ hB hG₀ hρ₀
      hflat C b coord hC
  obtain ⟨hW, hbound⟩ := restrictAll W hWU
  have hnonneg (n : ℕ) : 0 ≤ E₀ W n :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hlim : Tendsto (E₀ W) atTop (𝓝 0) :=
    squeeze_zero hnonneg hbound hsmall
  have hlimScaled : Tendsto (fun n => |t n| * E₀ W n) atTop (𝓝 0) :=
    squeeze_zero (fun n => mul_nonneg (abs_nonneg _) (hnonneg n))
      (fun n => mul_le_mul_of_nonneg_left (hbound n) (abs_nonneg _)) hscaled
  have hball : Metric.ball x₀ (r / 2) ⊆ U := by
    have hrad : r / 2 ≤ 8 * r := by linarith only [hr]
    exact Metric.ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall hrad).trans (hsub.trans hWU))
  exact ⟨r / 2, half_pos hr, hball, solve r' Y A a w hW t hlim hlimScaled⟩

private theorem checkedExpected :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
  let normal := fun x : E4 => (WithLp.ofLp (split x)).2
  let Z := {x : E4 | normal x = 0}
  ∀ (U : Set E4) (x₀ : E4), IsOpen U → x₀ ∈ U → U ⊆ Ball →
    ∀ R₀ : ℝ, 0 < R₀ →
    Metric.closedBall x₀ R₀ ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
∀ (ε : ℝ), |ε| = 1 →
  ∀ (G : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ),
  ContDiffOn ℝ ∞ G U → (∀ x ∈ U, (G x).PosDef) →
  ContDiffOn ℝ ∞ ρ U → (∀ i, ContDiffOn ℝ ∞ (B i) U) →
  G x₀ = 1 → ρ x₀ = 1 →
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
  (∀ x ∈ U, ∀ i j, J (fun i j => d i (B j)) B x i j = 0) →
  ∀ (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
    (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (coord : (Fin 2 × Fin 2) ≃ Fin 4),
  (∀ j, StrongReadAt 3 x₀ (C j)) →
    ∀ (r' : ℕ → Fin 4 → E4 → Quaternion ℝ)
      (Y : ℕ → E4 → Quaternion ℝ)
      (A : ℕ → Fin 4 → E4 → Quaternion ℝ)
      (a : ℕ → Fin 4 → Fin 4 → E4 → Quaternion ℝ)
      (w : ℕ → E4 → Quaternion ℝ),
    let R := fun (i : Fin 4) (n : ℕ) (x : E4) => r' n i x * (Y n x)⁻¹
    let E₀ := fun (W : Set E4) n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
    let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
    let Phys := fun (W : Set E4) =>
      let V := W \ Z
      let μ := volume.restrict V
      (∀ n, ContDiffOn ℝ 1 (Y n) W ∧ (∀ x ∈ W, ‖Y n x‖ = 1) ∧
        (∀ i, MemLp (r' n i) 2 (volume.restrict W)) ∧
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
          (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, D (A n) B j φ x⟫_ℝ ∂μ) = 0) ∧
        (∀ i x, x ∈ V → d i (Y n) x + C i n x * Y n x = Y n x * A n i x))
    Phys U →
    (∀ W : Set E4, W ⊆ U → Phys W ∧ ∀ n, E₀ W n ≤ E₀ U n) ∧
    ∀ t : ℕ → ℝ, Tendsto (E₀ U) atTop (𝓝 0) →
    Tendsto (fun n => |t n| * E₀ U n) atTop (𝓝 0) →
    ∃ d₀ : ℝ, 0 < d₀ ∧ Metric.ball x₀ d₀ ⊆ U ∧
    ∃ T : Fin 4 → ℕ → E4 → Quaternion ℝ,
      (∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x₀ d₀), ∀ j, T j n z = R j n z) ∧
      (∀ j n, Continuous (T j n)) ∧
      (∀ j, StrongReadAt 3 x₀ (T j)) ∧
      ∀ j, StrongReadAt 3 x₀ (fun n z => t n • T j n z) := one_off_axis_test_restricts_every_window_and_keeps_both_residual_scales

end KnotHolonomy.ProofExecution20261113.OriginalOneOffAxisTestRestrictsEveryWindowAndKeepsBothResidualScales
