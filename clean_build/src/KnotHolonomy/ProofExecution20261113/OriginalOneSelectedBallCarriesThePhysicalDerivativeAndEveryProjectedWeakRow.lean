import KnotHolonomy.ProofExecution20261113.OriginalUnitTransportAndTheActualRampDetermineTheEntireNormalizedGaugeRow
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
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4)
open Set Filter Metric MeasureTheory
open scoped ContDiff InnerProductSpace Classical _root_.Topology Matrix Matrix.Norms.Elementwise
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (Ball)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
  (StrongReadAt)

open OriginalOnePhysicalGaugeReadsBothScalesOnTheVerySameWindow
  (one_physical_gauge_reads_both_scales_on_the_very_same_window)
open OriginalASDEndHigherGraphAndPhysicalDecay (tailCutoff)
open OriginalUnitTransportAndTheActualRampDetermineTheEntireNormalizedGaugeRow
  (unit_transport_and_the_actual_ramp_determine_the_entire_normalized_gauge_row)

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSelectedBallCarriesThePhysicalDerivativeAndEveryProjectedWeakRow

theorem one_selected_ball_carries_the_physical_derivative_and_every_projected_weak_row :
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
    ∀ c : ℕ → ℝ,
    ((∀ n, c n = 1) ∨ (Tendsto (E₀ U) atTop (𝓝 0) ∧
      Tendsto (fun n => |c n| * E₀ U n) atTop (𝓝 0))) →
    ∀ j₀ len j : ℕ → ℕ,
    (∀ n, j₀ n ≤ j n → ∀ z ∈ U, Y n z = 1) →
    (∀ n, 0 < len n) →
    ((∀ n, j n < j₀ n) ∨ (∀ n, j₀ n ≤ j n ∧ j n < j₀ n + len n ∧ c n = (len n : ℝ))) → Tendsto len atTop atTop →
    ∀ s : E4 → ℝ, ContDiffOn ℝ ∞ s U →
    MapsTo s U (Ioo (5 / 2 : ℝ) (129 / 32)) →
    ∀ pert : Fin 4 → ℕ → E4 → Quaternion ℝ,
    ((∀ n, j₀ n ≤ j n ∧ j n < j₀ n + len n ∧ c n = (len n : ℝ)) →
      (∀ i, StrongReadAt 3 x₀ (pert i)) ∧
      (∀ i, StrongReadAt 3 x₀ (fun n z => c n • pert i n z)) ∧
      (∀ᶠ z in 𝓝 x₀, ∀ n i, C i n z = B i z + pert i n z)) →
    let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
    let global_q := fun (n : ℕ) (t : ℝ) =>
      (∑ i ∈ Finset.range (len n), θ (t - ((j₀ n : ℝ) + (i : ℝ)) + 3)) / (len n : ℝ)
    let q := fun n z => global_q n (s z + (j n : ℝ) - 3)
    let dq := fun (i : Fin 4) n z => fderiv ℝ (q n) z (EuclideanSpace.single i (1 : ℝ))
    let W := U \ Z
    volume.restrict W = volume.restrict U →
    ∀ η : ℝ, (η = 1 ∨ η = -1) →
    ∀ (raw g : ℕ → E4 → Quaternion ℝ) (χ : ℕ → E4 → E4)
      (A₁ : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ),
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
        5 / 32 ≤ ‖(1 - q (σ n) z) • w (σ n) z + q (σ n) z • (1 : Quaternion ℝ)‖ ^ 2 ∧
        let W₀ := fun y => η • A₁ y (g (σ n) (χ (σ n) y))
        let V := fun y => (1 - q (σ n) y) • W₀ y + q (σ n) y • (1 : Quaternion ℝ)
        let P := fun y => ‖V y‖⁻¹ • V y
        W₀ z = w (σ n) z ∧ DifferentiableAt ℝ P z ∧ ‖P z‖ = 1 ∧
          ∀ l,
            let row := (1 - q (σ n) z) • r' (σ n) l z - q (σ n) z • pert l (σ n) z +
              dq l (σ n) z • (1 - w (σ n) z);
            -((d l P z + B l z * P z - P z * A (σ n) l z) * star (P z)) =
              -((‖V z‖⁻¹ • (row - ⟪P z, row⟫_ℝ • P z)) * star (P z)) := by
  intro split normal Z U x₀ hU hx hUB R₀ hR₀ hbox ε hε G ρ B hG hpos hρ hB hG₀ hρ₀
    d D J hflat C b coord hC r' Y A a w E₀ g₀ Phys hphys hρpos hCc hre M hM hbound c hc
    j₀ len j hhigh _hlen hcase _htend s hs hmap pert hpert θ global_q q dq W hμ
    η hη raw g χ A₁ hread hχ hA hw hb
  have hnormal : Continuous normal :=
    ((WithLp.prod_continuous_ofLp 2 (EuclideanSpace ℝ (Fin 2)) ℂ).comp split.continuous).snd
  have hZ : IsClosed Z := isClosed_eq hnormal continuous_const
  have hW : IsOpen W := hU.sdiff hZ
  have hWU : W ⊆ U := fun _ hz => hz.1
  obtain ⟨σ, δ, T, F, hσ, hδ, hδU, _, hT, hF⟩ :=
    one_physical_gauge_reads_both_scales_on_the_very_same_window
      split U x₀ hU hx hUB R₀ hR₀ hbox ε hε G ρ B hG hpos hρ hB hG₀ hρ₀
      hflat C b coord hC r' Y A a w hphys hρpos hCc hre M hM hbound c hc
  have hnear : ∀ᶠ z in 𝓝 x₀,
      ∀ n, j₀ n ≤ j n → ∀ i, C i n z = B i z + pert i n z := by
    rcases hcase with hlow | hactive
    · exact Filter.Eventually.of_forall fun _ n hn => (not_le.mpr (hlow n) hn).elim
    · filter_upwards [(hpert hactive).2.2] with z hz
      exact fun n _ i => hz n i
  let S := {z : E4 | ∀ n, j₀ n ≤ j n → ∀ i, C i n z = B i z + pert i n z}
  have hSmem : S ∈ 𝓝 x₀ := hnear
  have hS : Metric.ball x₀ δ ∩ S ∈ 𝓝 x₀ :=
    inter_mem (Metric.ball_mem_nhds x₀ hδ) hSmem
  obtain ⟨δ', hδ', hsmall⟩ := Metric.mem_nhds_iff.mp hS
  let O := Metric.ball x₀ δ'
  have hsub : O ⊆ Metric.ball x₀ δ := fun _ hz => (hsmall hz).1
  have hOU : O ⊆ U := hsub.trans hδU
  have hle : (volume : Measure E4).restrict O ≤ volume.restrict (Metric.ball x₀ δ) :=
    Measure.restrict_mono hsub le_rfl
  refine ⟨σ, δ', hσ, hδ', hOU, ?_⟩
  intro n
  have hFn : F n =ᵐ[volume.restrict O] (fun z => w (σ n) z * (Y (σ n) z)⁻¹) :=
    ae_mono hle (hF n).1
  have hTn (i : Fin 4) :
      T i n =ᵐ[volume.restrict O] (fun z => r' (σ n) i z * (Y (σ n) z)⁻¹) :=
    ae_mono hle (hT i n).2
  have hCn (hj : j₀ (σ n) ≤ j (σ n)) (z : E4) (hz : z ∈ O) (i : Fin 4) :
      C i (σ n) z = B i z + pert i (σ n) z :=
    (hsmall hz).2 (σ n) hj i
  have hYn (z : E4) (hz : z ∈ O) : ‖Y (σ n) z‖ = 1 :=
    (hphys (σ n)).2.1 z (hOU hz)
  have hrows (z : E4) (hz : z ∈ O ∩ W) (i : Fin 4) :
      (B i z).re = 0 ∧ (C i (σ n) z).re = 0 ∧
      d i (F n) z = T i n z - B i z * F n z + F n z * C i (σ n) z ∧
      d i (Y (σ n)) z + C i (σ n) z * Y (σ n) z = Y (σ n) z * A (σ n) i z := by
    obtain ⟨hbz, hcz⟩ := hre (σ n) i z (hOU hz.1)
    have hdf := (hF n).2.2 i z (hsub hz.1)
    have hdy := (hphys (σ n)).2.2.2.2.2.2.2.2 i z hz.2
    exact ⟨hbz, hcz, hdf, hdy⟩
  exact unit_transport_and_the_actual_ramp_determine_the_entire_normalized_gauge_row
    U W O hU hW Metric.isOpen_ball hOU hWU hμ η hη
    (raw (σ n)) (g (σ n)) (hread (σ n)) (χ (σ n)) A₁ (hχ (σ n)) hA
    (w (σ n)) (F n) (Y (σ n)) (j₀ (σ n)) (len (σ n)) (j (σ n)) s hs hmap
    ((hF n).2.1.mono hsub) ((hphys (σ n)).1.mono hOU) hYn (hw (σ n)) hFn (hb (σ n))
    (A (σ n)) B (fun i => C i (σ n)) (r' (σ n)) (fun i => T i n)
    (fun i => pert i (σ n)) hTn (hhigh (σ n)) hCn hrows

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
    ∀ c : ℕ → ℝ,
    ((∀ n, c n = 1) ∨ (Tendsto (E₀ U) atTop (𝓝 0) ∧
      Tendsto (fun n => |c n| * E₀ U n) atTop (𝓝 0))) →
    ∀ j₀ len j : ℕ → ℕ,
    (∀ n, j₀ n ≤ j n → ∀ z ∈ U, Y n z = 1) →
    (∀ n, 0 < len n) →
    ((∀ n, j n < j₀ n) ∨ (∀ n, j₀ n ≤ j n ∧ j n < j₀ n + len n ∧ c n = (len n : ℝ))) → Tendsto len atTop atTop →
    ∀ s : E4 → ℝ, ContDiffOn ℝ ∞ s U →
    MapsTo s U (Ioo (5 / 2 : ℝ) (129 / 32)) →
    ∀ pert : Fin 4 → ℕ → E4 → Quaternion ℝ,
    ((∀ n, j₀ n ≤ j n ∧ j n < j₀ n + len n ∧ c n = (len n : ℝ)) →
      (∀ i, StrongReadAt 3 x₀ (pert i)) ∧
      (∀ i, StrongReadAt 3 x₀ (fun n z => c n • pert i n z)) ∧
      (∀ᶠ z in 𝓝 x₀, ∀ n i, C i n z = B i z + pert i n z)) →
    let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
    let global_q := fun (n : ℕ) (t : ℝ) =>
      (∑ i ∈ Finset.range (len n), θ (t - ((j₀ n : ℝ) + (i : ℝ)) + 3)) / (len n : ℝ)
    let q := fun n z => global_q n (s z + (j n : ℝ) - 3)
    let dq := fun (i : Fin 4) n z => fderiv ℝ (q n) z (EuclideanSpace.single i (1 : ℝ))
    let W := U \ Z
    volume.restrict W = volume.restrict U →
    ∀ η : ℝ, (η = 1 ∨ η = -1) →
    ∀ (raw g : ℕ → E4 → Quaternion ℝ) (χ : ℕ → E4 → E4)
      (A₁ : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ),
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
        5 / 32 ≤ ‖(1 - q (σ n) z) • w (σ n) z + q (σ n) z • (1 : Quaternion ℝ)‖ ^ 2 ∧
        let W₀ := fun y => η • A₁ y (g (σ n) (χ (σ n) y))
        let V := fun y => (1 - q (σ n) y) • W₀ y + q (σ n) y • (1 : Quaternion ℝ)
        let P := fun y => ‖V y‖⁻¹ • V y
        W₀ z = w (σ n) z ∧ DifferentiableAt ℝ P z ∧ ‖P z‖ = 1 ∧
          ∀ l,
            let row := (1 - q (σ n) z) • r' (σ n) l z - q (σ n) z • pert l (σ n) z +
              dq l (σ n) z • (1 - w (σ n) z);
            -((d l P z + B l z * P z - P z * A (σ n) l z) * star (P z)) =
              -((‖V z‖⁻¹ • (row - ⟪P z, row⟫_ℝ • P z)) * star (P z)) := one_selected_ball_carries_the_physical_derivative_and_every_projected_weak_row

end KnotHolonomy.ProofExecution20261113.OriginalOneSelectedBallCarriesThePhysicalDerivativeAndEveryProjectedWeakRow
