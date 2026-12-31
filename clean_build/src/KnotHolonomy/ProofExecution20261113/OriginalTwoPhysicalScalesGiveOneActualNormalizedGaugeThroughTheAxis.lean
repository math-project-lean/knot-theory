import KnotHolonomy.ProofExecution20261113.OriginalOneSequenceOfPhysicalFirstRowsGivesBothStrongResidualScales
import KnotHolonomy.ProofExecution20261113.OriginalTheTwoUnitGaugeScalesAreReadFromTheSinglePhysicalFirstTest
import KnotHolonomy.ProofExecution20261113.OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization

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
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4)
open Set Filter Metric MeasureTheory
open scoped ContDiff InnerProductSpace Classical _root_.Topology Matrix Matrix.Norms.Elementwise
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (Ball)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
  (StrongReadAt)
open OriginalOneSequenceOfPhysicalFirstRowsGivesBothStrongResidualScales
open OriginalTheTwoUnitGaugeScalesAreReadFromTheSinglePhysicalFirstTest
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoPhysicalScalesGiveOneActualNormalizedGaugeThroughTheAxis

private theorem fixedStrongRows
    (U : Set E4) (x : E4) (hU : IsOpen U) (hx : x ∈ U) (hUB : U ⊆ Ball)
    (B : Fin 4 → E4 → Quaternion ℝ)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) U) :
    ∀ i, StrongReadAt 3 x (fun _ => B i) := by
  intro i
  have hrows : StrongWithRowsAt 2 x (fun _ => B i) :=
    (the_actual_classical_rows_keep_their_strong_order_under_sums_products_and_inverse_square_root
      2 x (hUB hx)).2.1 (B i) U hU hx (hB i)
  exact hrows.2.1

/-- The weak tests stay on the entire punctured window. Only the identification
of the continuous residual needs the smaller ball. -/
private theorem puncturedWindows
    (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
    (W : Set E4) (hW : IsOpen W) (hWB : W ⊆ Ball)
    (x : E4) (r : ℝ) (hr : 0 < r)
    (hsub : Metric.closedBall x (8 * r) ⊆ W) :
    let Z := {z : E4 | (WithLp.ofLp (split z)).2 = 0}
    let H := Metric.ball x (r / 2)
    let V := W \ Z
    IsOpen V ∧ V ⊆ Ball ∧ V ⊆ W ∧
    x ∈ H ∧ H ⊆ W ∧ H ⊆ Ball ∧ H \ Z ⊆ V := by
  intro Z H V
  have hnormal : Continuous (fun z : E4 => (WithLp.ofLp (split z)).2) :=
    (WithLp.continuous_snd 2 (EuclideanSpace ℝ (Fin 2)) ℂ).comp split.continuous
  have hZ : IsClosed Z := isClosed_eq hnormal continuous_const
  have hVW : V ⊆ W := fun _ hz => hz.1
  have hsmall : r / 2 ≤ 8 * r := by linarith only [hr]
  have hHW : H ⊆ W :=
    Metric.ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall hsmall).trans hsub)
  exact ⟨hW.sdiff hZ, hVW.trans hWB, hVW, Metric.mem_ball_self (half_pos hr),
    hHW, hHW.trans hWB, fun _ hz => ⟨hHW hz.1, hz.2⟩⟩

/-- Assemble a single sample of the first equation without restricting
the integrals or transporting the comparison a second time. -/
private theorem singlePhysicalTest
    (W V H Z U : Set E4)
    (hVW : V ⊆ W) (hWU : W ⊆ U)
    (A B C R T : Fin 4 → E4 → Quaternion ℝ)
    (w b Y : E4 → Quaternion ℝ) :
    let μ := (volume : Measure E4).restrict V
    let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ) (z : E4) =>
      fderiv ℝ v z (EuclideanSpace.single i (1 : ℝ))
    let D := fun i (φ : E4 → Quaternion ℝ) z =>
      d i φ z + B i z * φ z - φ z * A i z
    (∀ i, ContDiffOn ℝ ∞ (B i) U) →
    ContDiffOn ℝ 1 Y W →
    (∀ z ∈ W, ‖Y z‖ = 1) →
    (∀ i, MemLp (R i) 2 (volume.restrict W)) →
    (∀ i, ContinuousOn (A i) V) →
    MemLp w 2 μ →
    (∀ φ : E4 → Quaternion ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∀ i, (∫ z, ⟪R i z, φ z⟫_ℝ ∂μ) +
        (∫ z, ⟪w z, D i φ z⟫_ℝ ∂μ) = 0) →
    (∀ i z, z ∈ V → d i Y z + C i z * Y z = Y z * A i z) →
    ((∀ᵐ z ∂μ, ‖b z‖ = 1) ∧ MemLp (w - b) 2 μ) →
    (∀ᵐ z ∂volume.restrict H, ∀ i, T i z = R i z * (Y z)⁻¹) →
    (∀ i, ContinuousOn (A i) V) ∧
    (∀ i, ContinuousOn (B i) V) ∧
    MemLp w 2 μ ∧
    (∀ i, MemLp (R i) 2 μ) ∧
    ContDiffOn ℝ 1 Y V ∧
    (∀ z ∈ V, ‖Y z‖ = 1) ∧
    (∀ i z, z ∈ V → d i Y z + C i z * Y z = Y z * A i z) ∧
    (∀ᵐ z ∂μ, ‖b z‖ = 1) ∧
    MemLp (w - b) 2 μ ∧
    (∀ᵐ z ∂volume.restrict (H \ Z), ∀ i, T i z = R i z * (Y z)⁻¹) ∧
    ∀ φ : E4 → Quaternion ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∀ i, (∫ z, ⟪R i z, φ z⟫_ℝ ∂μ) +
        (∫ z, ⟪w z, D i φ z⟫_ℝ ∂μ) = 0 := by
  intro μ d D hB hY hunit hR hA hw htest hgauge hb heq
  have hVU := hVW.trans hWU
  have hBV (i : Fin 4) : ContinuousOn (B i) V :=
    (hB i).continuousOn.mono hVU
  have hRV (i : Fin 4) : MemLp (R i) 2 μ :=
    (hR i).mono_measure (Measure.restrict_mono hVW le_rfl)
  have hsmall : H \ Z ⊆ H := fun _ hz => hz.1
  exact ⟨hA, hBV, hw, hRV, hY.mono hVW, fun z hz => hunit z (hVW hz),
    hgauge, hb.1, hb.2, ae_restrict_of_ae_restrict_of_subset hsmall heq, htest⟩

theorem two_physical_scales_give_one_actual_normalized_gauge_through_the_axis :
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
  (∀ i z, z ∈ U → (B i z).re = 0) →
  (∀ n i z, z ∈ U → (C i n z).re = 0) →
    ∃ W : Set E4, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
    ∃ r : ℝ, 0 < r ∧ 8 * r < R₀ ∧
    Metric.closedBall x₀ (8 * r) ⊆ W ∧
    ∃ θ : E4 → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
    EqOn θ 1 (Metric.closedBall x₀ r) ∧
    tsupport θ ⊆ Metric.ball x₀ (2 * r) ∧
    ∃ K : Set E4, IsCompact K ∧ K ⊆ Metric.ball x₀ R₀ ∧
    K ⊆ Metric.closedBall x₀ (8 * r) ∧
    ∃ E : ℝ, 0 ≤ E ∧
    ∀ (r' : ℕ → Fin 4 → E4 → Quaternion ℝ)
      (Y : ℕ → E4 → Quaternion ℝ)
      (A : ℕ → Fin 4 → E4 → Quaternion ℝ)
      (a : ℕ → Fin 4 → Fin 4 → E4 → Quaternion ℝ)
      (w : ℕ → E4 → Quaternion ℝ),
    let R := fun (i : Fin 4) (n : ℕ) (x : E4) => r' n i x * (Y n x)⁻¹
    let E₀ := fun n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
    let V := W \ Z
    let μ := volume.restrict V
    let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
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
      (∀ i x, x ∈ V → d i (Y n) x + C i n x * Y n x = Y n x * A n i x)) →
    ∀ b : ℕ → E4 → Quaternion ℝ,
    (∀ n, (∀ᵐ z ∂μ, ‖b n z‖ = 1) ∧ MemLp (w n - b n) 2 μ) →
    Tendsto (fun n => (eLpNorm (w n - b n) 2 μ).toReal) atTop (𝓝 0) →
    ∀ t : ℕ → ℝ, Tendsto E₀ atTop (𝓝 0) →
    Tendsto (fun n => |t n| * E₀ n) atTop (𝓝 0) →
    ∃ T : Fin 4 → ℕ → E4 → Quaternion ℝ,
      (∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x₀ (r / 2)), ∀ j, T j n z = R j n z) ∧
      (∀ j n, Continuous (T j n)) ∧
      (∀ j, StrongReadAt 3 x₀ (T j)) ∧
      (∀ j, StrongReadAt 3 x₀ (fun n z => t n • T j n z)) ∧
        let W' := fun n z => w n z * (Y n z)⁻¹
        ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (F : ℕ → E4 → Quaternion ℝ) (δ : ℝ),
          0 < δ ∧ Metric.ball x₀ δ ⊆ Metric.ball x₀ (r / 2) ∧
          (∀ n, F n =ᵐ[volume.restrict (Metric.ball x₀ δ)] W' (σ n) ∧
            ContDiffOn ℝ 1 (F n) (Metric.ball x₀ δ) ∧
            ∀ z ∈ Metric.ball x₀ δ, 1 / 2 ≤ ‖F n z‖ ∧
              ∀ i, fderiv ℝ (F n) z (EuclideanSpace.single i (1 : ℝ)) =
                T i (σ n) z - B i z * F n z + F n z * C i (σ n) z) ∧
          let L := fun n z => ‖F n z‖⁻¹
          let P := fun n z => L n z • F n z
          let α := fun (i : Fin 4) n z =>
            -((L n z • (T i (σ n) z - ⟪P n z, T i (σ n) z⟫_ℝ • P n z)) * star (P n z))
          (∀ n, ∀ z ∈ Metric.ball x₀ δ, ‖P n z‖ = 1) ∧
          StrongWithRowsAt 3 x₀ P ∧
          (∀ i, StrongReadAt 3 x₀ (α i)) ∧
          ∀ i, StrongReadAt 3 x₀ (fun n z => t (σ n) • α i n z) := by
  intro split normal Z U x₀ hU hx hUB R₀ hR₀ hbox ε hε G ρ B hG hpos hρ hB hG₀ hρ₀ d D J hflat C basis coord hC hBre hCre
  obtain ⟨W, hW, hxW, hWU, r, hr, hrR, hsub,
      θ, hθ, hθc, hθone, hθs, K, hK, hKR, hK8, E, hE, solve⟩ :=
    one_sequence_of_physical_first_rows_gives_both_strong_residual_scales
      split U x₀ hU hx hUB R₀ hR₀ hbox ε hε G ρ B hG hpos hρ hB hG₀ hρ₀
      hflat C basis coord hC
  refine ⟨W, hW, hxW, hWU, r, hr, hrR, hsub,
    θ, hθ, hθc, hθone, hθs, K, hK, hKR, hK8, E, hE, ?_⟩
  intro r' Y A a w R E₀ V μ g₀ hphysical b hb hlimb t hlim hscaled
  obtain ⟨T, heq, hcont, hT, htT⟩ :=
    solve r' Y A a w hphysical t hlim hscaled
  refine ⟨T, heq, hcont, hT, htT, ?_⟩
  intro W'
  let H := Metric.ball x₀ (r / 2)
  obtain ⟨hV, hVB, hVW, hxH, hHW, hHB, hSV⟩ :=
    puncturedWindows split W hW (hWU.trans hUB) x₀ r hr hsub
  have hfixed := fixedStrongRows U x₀ hU hx hUB B hB
  have hre (n : ℕ) (i : Fin 4) (z : E4) (hz : z ∈ H) :
      (B i z).re = 0 ∧ (C i n z).re = 0 := by
    have hzU := hWU (hHW hz)
    exact ⟨hBre i z hzU, hCre n i z hzU⟩
  refine the_two_unit_gauge_scales_are_read_from_the_single_physical_first_test
    split H Metric.isOpen_ball hHB x₀ hxH V hV hVB hSV A
    (fun i _ => B i) C (fun i n => r' n i) T w b Y
    ?_ hlimb hfixed hC hT hre t htT
  intro n
  have hn := hphysical n
  have hweak := hn.2.2.2.2.2
  have htests := hweak.2.2
  have hfirst (φ : E4 → Quaternion ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ V) :
      ∀ i, (∫ z, ⟪r' n i z, φ z⟫_ℝ ∂μ) +
        (∫ z, ⟪w n z, D (A n) B i φ z⟫_ℝ ∂μ) = 0 :=
    (htests.1 φ hφ hc hs).1
  have hgauge (i : Fin 4) (z : E4) (hz : z ∈ V) :
      d i (Y n) z + C i n z * Y n z = Y n z * A n i z :=
    htests.2 i z hz
  have hrep : ∀ᵐ z ∂volume.restrict H,
      ∀ i, T i n z = r' n i z * (Y n z)⁻¹ := heq n
  exact singlePhysicalTest W V H Z U hVW hWU (A n) B
    (fun i => C i n) (r' n) (fun i => T i n) (w n) (b n) (Y n)
    hB hn.1 hn.2.1 hn.2.2.1 hweak.1 hweak.2.1
    hfirst hgauge (hb n) hrep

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
  (∀ i z, z ∈ U → (B i z).re = 0) →
  (∀ n i z, z ∈ U → (C i n z).re = 0) →
    ∃ W : Set E4, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
    ∃ r : ℝ, 0 < r ∧ 8 * r < R₀ ∧
    Metric.closedBall x₀ (8 * r) ⊆ W ∧
    ∃ θ : E4 → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
    EqOn θ 1 (Metric.closedBall x₀ r) ∧
    tsupport θ ⊆ Metric.ball x₀ (2 * r) ∧
    ∃ K : Set E4, IsCompact K ∧ K ⊆ Metric.ball x₀ R₀ ∧
    K ⊆ Metric.closedBall x₀ (8 * r) ∧
    ∃ E : ℝ, 0 ≤ E ∧
    ∀ (r' : ℕ → Fin 4 → E4 → Quaternion ℝ)
      (Y : ℕ → E4 → Quaternion ℝ)
      (A : ℕ → Fin 4 → E4 → Quaternion ℝ)
      (a : ℕ → Fin 4 → Fin 4 → E4 → Quaternion ℝ)
      (w : ℕ → E4 → Quaternion ℝ),
    let R := fun (i : Fin 4) (n : ℕ) (x : E4) => r' n i x * (Y n x)⁻¹
    let E₀ := fun n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
    let V := W \ Z
    let μ := volume.restrict V
    let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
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
      (∀ i x, x ∈ V → d i (Y n) x + C i n x * Y n x = Y n x * A n i x)) →
    ∀ b : ℕ → E4 → Quaternion ℝ,
    (∀ n, (∀ᵐ z ∂μ, ‖b n z‖ = 1) ∧ MemLp (w n - b n) 2 μ) →
    Tendsto (fun n => (eLpNorm (w n - b n) 2 μ).toReal) atTop (𝓝 0) →
    ∀ t : ℕ → ℝ, Tendsto E₀ atTop (𝓝 0) →
    Tendsto (fun n => |t n| * E₀ n) atTop (𝓝 0) →
    ∃ T : Fin 4 → ℕ → E4 → Quaternion ℝ,
      (∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x₀ (r / 2)), ∀ j, T j n z = R j n z) ∧
      (∀ j n, Continuous (T j n)) ∧
      (∀ j, StrongReadAt 3 x₀ (T j)) ∧
      (∀ j, StrongReadAt 3 x₀ (fun n z => t n • T j n z)) ∧
        let W' := fun n z => w n z * (Y n z)⁻¹
        ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (F : ℕ → E4 → Quaternion ℝ) (δ : ℝ),
          0 < δ ∧ Metric.ball x₀ δ ⊆ Metric.ball x₀ (r / 2) ∧
          (∀ n, F n =ᵐ[volume.restrict (Metric.ball x₀ δ)] W' (σ n) ∧
            ContDiffOn ℝ 1 (F n) (Metric.ball x₀ δ) ∧
            ∀ z ∈ Metric.ball x₀ δ, 1 / 2 ≤ ‖F n z‖ ∧
              ∀ i, fderiv ℝ (F n) z (EuclideanSpace.single i (1 : ℝ)) =
                T i (σ n) z - B i z * F n z + F n z * C i (σ n) z) ∧
          let L := fun n z => ‖F n z‖⁻¹
          let P := fun n z => L n z • F n z
          let α := fun (i : Fin 4) n z =>
            -((L n z • (T i (σ n) z - ⟪P n z, T i (σ n) z⟫_ℝ • P n z)) * star (P n z))
          (∀ n, ∀ z ∈ Metric.ball x₀ δ, ‖P n z‖ = 1) ∧
          StrongWithRowsAt 3 x₀ P ∧
          (∀ i, StrongReadAt 3 x₀ (α i)) ∧
          ∀ i, StrongReadAt 3 x₀ (fun n z => t (σ n) • α i n z) := two_physical_scales_give_one_actual_normalized_gauge_through_the_axis

end KnotHolonomy.ProofExecution20261113.OriginalTwoPhysicalScalesGiveOneActualNormalizedGaugeThroughTheAxis
