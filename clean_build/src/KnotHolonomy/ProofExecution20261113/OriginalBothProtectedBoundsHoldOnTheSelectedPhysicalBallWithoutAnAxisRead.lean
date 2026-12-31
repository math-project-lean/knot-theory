import KnotHolonomy.ProofExecution20261113.OriginalTheSameMovingLiftTransfersBothProtectedBoundsOntoOnePhysicalBall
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

open OriginalOnePhysicalGaugeReadsBothScalesOnTheVerySameWindow
open OriginalTheSameMovingLiftTransfersBothProtectedBoundsOntoOnePhysicalBall

namespace KnotHolonomy.ProofExecution20261113.OriginalBothProtectedBoundsHoldOnTheSelectedPhysicalBallWithoutAnAxisRead

theorem both_protected_bounds_hold_on_the_selected_physical_ball_without_an_axis_read :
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
    (_b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (_coord : (Fin 2 × Fin 2) ≃ Fin 4),
  (∀ j, StrongReadAt 3 x₀ (C j)) →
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
    (∀ x ∈ U, 0 < ρ x) →
    (∀ n i, ContinuousOn (C i n) U) →
    (∀ n i z, z ∈ U → (B i z).re = 0 ∧ (C i n z).re = 0) →
    ∀ M : ℝ, 0 ≤ M → (∀ n, E₀ U n ≤ M) →
    ∀ t : ℕ → ℝ,
    ((∀ n, t n = 1) ∨ (Tendsto (E₀ U) atTop (𝓝 0) ∧
      Tendsto (fun n => |t n| * E₀ U n) atTop (𝓝 0))) →
    ∀ W : Set E4, IsOpen W → W ⊆ U → volume.restrict W = volume.restrict U →
    ∀ η : ℝ, (η = 1 ∨ η = -1) →
    ∀ (raw g : ℕ → E4 → Quaternion ℝ) (χ : ℕ → E4 → E4)
      (A₁ : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ) (q : ℕ → E4 → ℝ),
    (∀ n,
          ∀ (V : Set E4) (χ : E4 → E4) (A : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
            (F Y : E4 → Quaternion ℝ), IsOpen V →
            (∀ z ∈ V, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
            (∀ u : Quaternion ℝ, ContinuousOn (fun z => A z u) V) →
            ContinuousOn F V → ContinuousOn Y V →
            (∀ z ∈ V, ‖Y z‖ = 1) →
            (∀ᵐ z ∂volume.restrict V,
              F z = A z (raw n (χ z)) * (Y z)⁻¹) →
            ContinuousOn (g n ∘ χ) V ∧
            ContinuousOn (g n) (χ '' V) ∧
            (g n =ᵐ[volume.restrict (χ '' V)] raw n) ∧
            ∀ z ∈ V,
              A z (g n (χ z)) = F z * Y z ∧
              ‖g n (χ z)‖ = ‖F z‖ ∧
              (F z ≠ 0 →
                (‖F z‖⁻¹ • F z) * Y z =
                  ‖A z (g n (χ z))‖⁻¹ • A z (g n (χ z)))) →
    (∀ n z, z ∈ W → ContDiffAt ℝ 1 (χ n) z ∧
      (fderiv ℝ (χ n) z).IsInvertible ∧ A₁ z 1 = 1) →
    (∀ u, ContinuousOn (fun z => A₁ z u) W) →
    (∀ n, ∀ᵐ z ∂volume.restrict W, w n z = η • A₁ z (raw n (χ n z))) →
    (∀ n z, z ∈ W → ‖g n (χ n z)‖ ≤ 2 ∧
      5 / 32 ≤ ‖(1 - q n z) • (η • g n (χ n z)) + q n z • (1 : Quaternion ℝ)‖ ^ 2) →
    ∃ (σ : ℕ → ℕ) (δ : ℝ), StrictMono σ ∧ 0 < δ ∧ Metric.ball x₀ δ ⊆ U ∧
      ∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x₀ δ), ‖w (σ n) z‖ ≤ 2 ∧
        5 / 32 ≤ ‖(1 - q (σ n) z) • w (σ n) z + q (σ n) z • (1 : Quaternion ℝ)‖ ^ 2 := by
  intro split normal Z U x₀ hU hx hUB R₀ hR₀ hbox ε hε G ρ B hG hpos hρ hB hG₀ hρ₀
    d D J hflat C b coord hC r' Y A a w E₀ g₀ Phys hphys hρpos hCc hre M hM hbound t ht
    W hW hWU hμ η hη raw g χ A₁ q hread hχ hA hw hb
  obtain ⟨σ, δ, _, F, hσ, hδ, hδU, _, _, hF⟩ :=
    one_physical_gauge_reads_both_scales_on_the_very_same_window
      split U x₀ hU hx hUB R₀ hR₀ hbox ε hε G ρ B hG hpos hρ hB hG₀ hρ₀
      hflat C b coord hC r' Y A a w hphys hρpos hCc hre M hM hbound t ht
  refine ⟨σ, δ, hσ, hδ, hδU, ?_⟩
  intro n
  exact the_same_moving_lift_transfers_both_protected_bounds_onto_one_physical_ball
    U W (Metric.ball x₀ δ) hW Metric.isOpen_ball hδU hWU hμ η hη
    (raw (σ n)) (g (σ n)) (hread (σ n)) (χ (σ n)) A₁ (hχ (σ n)) hA
    (w (σ n)) (F n) (Y (σ n)) (q (σ n)) (hF n).2.1.continuousOn
    ((hphys (σ n)).1.continuousOn.mono hδU)
    (fun z hz => (hphys (σ n)).2.1 z (hδU hz)) (hw (σ n)) (hF n).1 (hb (σ n))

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
    (_b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (_coord : (Fin 2 × Fin 2) ≃ Fin 4),
  (∀ j, StrongReadAt 3 x₀ (C j)) →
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
    (∀ x ∈ U, 0 < ρ x) →
    (∀ n i, ContinuousOn (C i n) U) →
    (∀ n i z, z ∈ U → (B i z).re = 0 ∧ (C i n z).re = 0) →
    ∀ M : ℝ, 0 ≤ M → (∀ n, E₀ U n ≤ M) →
    ∀ t : ℕ → ℝ,
    ((∀ n, t n = 1) ∨ (Tendsto (E₀ U) atTop (𝓝 0) ∧
      Tendsto (fun n => |t n| * E₀ U n) atTop (𝓝 0))) →
    ∀ W : Set E4, IsOpen W → W ⊆ U → volume.restrict W = volume.restrict U →
    ∀ η : ℝ, (η = 1 ∨ η = -1) →
    ∀ (raw g : ℕ → E4 → Quaternion ℝ) (χ : ℕ → E4 → E4)
      (A₁ : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ) (q : ℕ → E4 → ℝ),
    (∀ n,
          ∀ (V : Set E4) (χ : E4 → E4) (A : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
            (F Y : E4 → Quaternion ℝ), IsOpen V →
            (∀ z ∈ V, ContDiffAt ℝ 1 χ z ∧ (fderiv ℝ χ z).IsInvertible) →
            (∀ u : Quaternion ℝ, ContinuousOn (fun z => A z u) V) →
            ContinuousOn F V → ContinuousOn Y V →
            (∀ z ∈ V, ‖Y z‖ = 1) →
            (∀ᵐ z ∂volume.restrict V,
              F z = A z (raw n (χ z)) * (Y z)⁻¹) →
            ContinuousOn (g n ∘ χ) V ∧
            ContinuousOn (g n) (χ '' V) ∧
            (g n =ᵐ[volume.restrict (χ '' V)] raw n) ∧
            ∀ z ∈ V,
              A z (g n (χ z)) = F z * Y z ∧
              ‖g n (χ z)‖ = ‖F z‖ ∧
              (F z ≠ 0 →
                (‖F z‖⁻¹ • F z) * Y z =
                  ‖A z (g n (χ z))‖⁻¹ • A z (g n (χ z)))) →
    (∀ n z, z ∈ W → ContDiffAt ℝ 1 (χ n) z ∧
      (fderiv ℝ (χ n) z).IsInvertible ∧ A₁ z 1 = 1) →
    (∀ u, ContinuousOn (fun z => A₁ z u) W) →
    (∀ n, ∀ᵐ z ∂volume.restrict W, w n z = η • A₁ z (raw n (χ n z))) →
    (∀ n z, z ∈ W → ‖g n (χ n z)‖ ≤ 2 ∧
      5 / 32 ≤ ‖(1 - q n z) • (η • g n (χ n z)) + q n z • (1 : Quaternion ℝ)‖ ^ 2) →
    ∃ (σ : ℕ → ℕ) (δ : ℝ), StrictMono σ ∧ 0 < δ ∧ Metric.ball x₀ δ ⊆ U ∧
      ∀ n, ∀ᵐ z ∂volume.restrict (Metric.ball x₀ δ), ‖w (σ n) z‖ ≤ 2 ∧
        5 / 32 ≤ ‖(1 - q (σ n) z) • w (σ n) z + q (σ n) z • (1 : Quaternion ℝ)‖ ^ 2 := both_protected_bounds_hold_on_the_selected_physical_ball_without_an_axis_read

end KnotHolonomy.ProofExecution20261113.OriginalBothProtectedBoundsHoldOnTheSelectedPhysicalBallWithoutAnAxisRead
