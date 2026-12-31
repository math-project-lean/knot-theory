import KnotHolonomy.ProofExecution20261113.OriginalTheActualCoulombRepresentativeIsPointwiseCauchyOnJustOneSmallerBall
import KnotHolonomy.ProofExecution20261113.OriginalBothMovingRegionsHaveOneAndTheSameScaledQuaternionRead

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
local notation "E4" => OriginalCoulombSameFieldHasItsActualHigherWeakJets.E4
open Set Filter Metric MeasureTheory
open scoped ContDiff InnerProductSpace Classical _root_.Topology Matrix Matrix.Norms.Elementwise
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (Ball)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
  (StrongReadAt local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation)
open OriginalASDEndHigherGraphAndPhysicalDecay (tailCutoff tailCutoff_contDiff)
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization (StrongWithRowsAt)
open OriginalTheActualCoulombRepresentativeIsPointwiseCauchyOnJustOneSmallerBall
open OriginalBothMovingRegionsHaveOneAndTheSameScaledQuaternionRead
open private reindexRead from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames
open private backgroundRow from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualCoulombRepresentativeIsPointwiseCauchyOnJustOneSmallerBall

namespace KnotHolonomy.ProofExecution20261113.OriginalOneBadPhysicalCenterAlreadyGivesTheTwoStrongNormalizedRows

private theorem extendLower {U O : Set E4} (hO : IsOpen O) (hOU : O ⊆ U)
    (q : E4 → ℝ) (F raw : E4 → Quaternion ℝ)
    (hq : ContinuousOn q O) (hf : ContinuousOn F O)
    (he : F =ᵐ[volume.restrict O] raw)
    (hb : ∀ᵐ z ∂volume.restrict U,
      5 / 32 ≤ ‖(1 - q z) • raw z + q z • (1 : Quaternion ℝ)‖ ^ 2) :
    ∀ z ∈ O, 5 / 32 ≤ ‖(1 - q z) • F z + q z • (1 : Quaternion ℝ)‖ ^ 2 := by
  let g : E4 → ℝ := fun z => ‖(1 - q z) • F z + q z • (1 : Quaternion ℝ)‖ ^ 2
  have hg : ContinuousOn g O :=
    (((((continuousOn_const (c := (1 : ℝ))).sub hq).smul hf).add
      (hq.smul (continuousOn_const (c := (1 : Quaternion ℝ))))).norm).pow 2
  have hle : (volume : Measure E4).restrict O ≤ volume.restrict U :=
    Measure.restrict_mono hOU le_rfl
  have hmax : (fun z => max (g z) (5 / 32)) =ᵐ[volume.restrict O] g := by
    filter_upwards [he, ae_mono hle hb] with z hz h
    apply max_eq_left
    unfold g
    rw [hz]
    exact h
  have heq : EqOn (fun z => max (g z) (5 / 32)) g O :=
    Measure.eqOn_open_of_ae_eq (μ := (volume : Measure E4)) hmax hO
      (hg.sup (continuousOn_const (c := (5 / 32 : ℝ)))) hg
  intro z hz
  exact le_trans (le_max_right (g z) (5 / 32)) (le_of_eq (heq hz))

private theorem rampContinuous {U : Set E4} {s : E4 → ℝ} (hs : ContinuousOn s U)
    (j₀ L j : ℕ) :
    ContinuousOn (fun z =>
      (∑ i ∈ Finset.range L, tailCutoff (25 / 2)
        (4 * (s z + (j : ℝ) - 3 - ((j₀ : ℝ) + (i : ℝ)) + 3))) / (L : ℝ)) U := by
  apply ContinuousOn.div_const
  apply continuousOn_finsetSum
  intro i _
  have ht : ContinuousOn (fun z =>
      4 * (s z + (j : ℝ) - 3 - ((j₀ : ℝ) + (i : ℝ)) + 3)) U :=
    (continuousOn_const (c := (4 : ℝ))).mul
      ((((hs.add (continuousOn_const (c := (j : ℝ)))).sub (continuousOn_const (c := (3 : ℝ)))).sub
      (continuousOn_const (c := ((j₀ : ℝ) + (i : ℝ))))).add (continuousOn_const (c := (3 : ℝ))))
  exact (tailCutoff_contDiff (25 / 2)).continuous.comp_continuousOn ht

private theorem highRows (x : E4) (j₀ L j : ℕ → ℕ) (c : ℕ → ℝ)
    (hj : (∀ n, j n < j₀ n) ∨
      (∀ n, j₀ n ≤ j n ∧ j n < j₀ n + L n ∧ c n = (L n : ℝ)))
    (B : Fin 4 → E4 → Quaternion ℝ) (C X : Fin 4 → ℕ → E4 → Quaternion ℝ)
    (hdata : (∀ n, j₀ n ≤ j n ∧ j n < j₀ n + L n ∧ c n = (L n : ℝ)) →
      (∀ i, StrongReadAt 3 x (X i)) ∧
      (∀ i, StrongReadAt 3 x (fun n z => c n • X i n z)) ∧
      (∀ᶠ z in 𝓝 x, ∀ n i, C i n z = B i z + X i n z))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hhigh : ∀ n, j₀ (σ n) ≤ j (σ n) ∧ j (σ n) < j₀ (σ n) + L (σ n) ∧
      c (σ n) = (L (σ n) : ℝ)) :
    (∀ i, StrongReadAt 3 x (X i ∘ σ)) ∧
    (∀ i, StrongReadAt 3 x (fun n z => c (σ n) • X i (σ n) z)) ∧
    (∀ᶠ z in 𝓝 x, ∀ n i, C i (σ n) z = B i z + X i (σ n) z) := by
  have hall := hj.resolve_left (fun hlo => (not_lt_of_ge (hhigh 0).1) (hlo (σ 0)))
  obtain ⟨hX, hcX, he⟩ := hdata hall
  refine ⟨fun i => reindexRead (hX i) σ (Or.inr hσ.tendsto_atTop),
    fun i => reindexRead (hcX i) σ (Or.inr hσ.tendsto_atTop), ?_⟩
  filter_upwards [he] with z hz
  exact fun n i => hz (σ n) i

theorem one_bad_physical_center_already_gives_the_two_strong_normalized_rows :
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
    (∀ x ∈ U, 0 < ρ x) →
    (∀ n i, ContinuousOn (C i n) U) →
    (∀ n i z, z ∈ U → (B i z).re = 0 ∧ (C i n z).re = 0) →
    ∀ M : ℝ, 0 ≤ M → (∀ n, E₀ U n ≤ M) →
    ∀ c : ℕ → ℝ,
    ((∀ n, c n = 1) ∨ (Tendsto (E₀ U) atTop (𝓝 0) ∧
      Tendsto (fun n => |c n| * E₀ U n) atTop (𝓝 0))) →
    (∀ n, ∀ᵐ z ∂volume.restrict U, ‖w n z * (Y n z)⁻¹‖ ≤ 2) →
    ∀ (j₀ L j : ℕ → ℕ), (∀ n, 0 < L n) →
    ((∀ n, j n < j₀ n) ∨ (∀ n, j₀ n ≤ j n ∧ j n < j₀ n + L n ∧ c n = (L n : ℝ))) → Tendsto L atTop atTop →
    ∀ s : E4 → ℝ, ContDiffOn ℝ ∞ s U →
    MapsTo s U (Ioo (5 / 2 : ℝ) (129 / 32)) →
    ∀ X : Fin 4 → ℕ → E4 → Quaternion ℝ,
    ((∀ n, j₀ n ≤ j n ∧ j n < j₀ n + L n ∧ c n = (L n : ℝ)) →
      (∀ i, StrongReadAt 3 x₀ (X i)) ∧
      (∀ i, StrongReadAt 3 x₀ (fun n z => c n • X i n z)) ∧
      (∀ᶠ z in 𝓝 x₀, ∀ n i, C i n z = B i z + X i n z)) →
    let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
    let global_q := fun (n : ℕ) (t : ℝ) =>
      (∑ i ∈ Finset.range (L n), θ (t - ((j₀ n : ℝ) + (i : ℝ)) + 3)) / (L n : ℝ)
    let q := fun n z => global_q n (s z + (j n : ℝ) - 3)
    let dq := fun (i : Fin 4) n z => fderiv ℝ (q n) z (EuclideanSpace.single i (1 : ℝ))
    let raw := fun n z => w n z * (Y n z)⁻¹
    (∀ n, ∀ᵐ z ∂volume.restrict U,
      5 / 32 ≤ ‖(1 - q n z) • raw n z + q n z • (1 : Quaternion ℝ)‖ ^ 2) →
    ∃ (σ : ℕ → ℕ) (δ : ℝ) (T : Fin 4 → ℕ → E4 → Quaternion ℝ)
      (F : ℕ → E4 → Quaternion ℝ),
      StrictMono σ ∧ 0 < δ ∧ Metric.ball x₀ δ ⊆ U ∧
      (∀ i, StrongReadAt 3 x₀ (T i) ∧
        StrongReadAt 3 x₀ (fun n z => c (σ n) • T i n z)) ∧
      (∀ i n, Continuous (T i n) ∧
        T i n =ᵐ[volume.restrict (Metric.ball x₀ δ)] R i (σ n)) ∧
      (∀ n, F n =ᵐ[volume.restrict (Metric.ball x₀ δ)] (raw (σ n)) ∧
        ContDiffOn ℝ 1 (F n) (Metric.ball x₀ δ) ∧
        ∀ i z, z ∈ Metric.ball x₀ δ →
          d i (F n) z = T i n z - B i z * F n z + F n z * C i (σ n) z) ∧
      (∀ z ∈ Metric.ball x₀ δ, CauchySeq (fun n => F n z)) ∧
      (∀ n, ∀ z ∈ Metric.ball x₀ δ, ‖F n z‖ ≤ 2) ∧
      (∀ i, StrongReadAt 3 x₀ (C i ∘ σ)) ∧
      let X' := fun i => X i ∘ σ
      let q' := q ∘ σ
      let dq' := fun i => dq i ∘ σ
      let V := fun n z => (1 - q' n z) • F n z + q' n z • (1 : Quaternion ℝ)
      let R' := fun i n z =>
        (1 - q' n z) • T i n z - q' n z • X' i n z + dq' i n z • (1 - F n z)
      let l := fun n z => ‖V n z‖⁻¹
      let P := fun n z => l n z • V n z
      let α := fun i n z =>
        -((l n z • (R' i n z - ⟪P n z, R' i n z⟫_ℝ • P n z)) * star (P n z))
      ∃ τ : ℕ → ℕ, StrictMono τ ∧
      StrongWithRowsAt 3 x₀ (P ∘ τ) ∧
      (∀ i, StrongReadAt 3 x₀ (α i ∘ τ)) ∧
      ∀ i, StrongReadAt 3 x₀ (fun n z => c (σ (τ n)) • α i (τ n) z) := by
  intro split normal Z U x₀ hU hx hUB R₀ hR₀ hbox ε hε G ρ B hG hpos hρ hB hG₀ hρ₀
    d D J hflat C b coord hC r' Y A a w R E₀ g₀ Phys hphys hρpos hCc hre M hM hbound c hc hraw
    j₀ L j hL hj htop s hs hsU X hdata θ global_q q dq raw hmin
  obtain ⟨σ, δ, T, F, hσ, hδ, hδU, hT, hTe, hF, hpoint, hb, hCσ⟩ :=
    the_actual_coulomb_representative_is_pointwise_cauchy_on_just_one_smaller_ball
      split U x₀ hU hx hUB R₀ hR₀ hbox ε hε G ρ B hG hpos hρ hB hG₀ hρ₀
      hflat C b coord hC r' Y A a w hphys hρpos hCc hre M hM hbound c hc hraw
  refine ⟨σ, δ, T, F, hσ, hδ, hδU, hT, hTe, hF, hpoint, hb, hCσ, ?_⟩
  let O := Metric.ball x₀ δ
  have hxO : x₀ ∈ O := mem_ball_self hδ
  have hO : IsOpen O := isOpen_ball
  have hq (n : ℕ) : ContinuousOn (q n) O :=
    (rampContinuous hs.continuousOn (j₀ n) (L n) (j n)).mono hδU
  have hlow (n : ℕ) : ∀ z ∈ O,
      5 / 32 ≤ ‖(1 - q (σ n) z) • F n z + q (σ n) z • (1 : Quaternion ℝ)‖ ^ 2 :=
    extendLower hO hδU (q (σ n)) (F n) (raw (σ n)) (hq (σ n))
      (hF n).2.1.continuousOn (hF n).1 (hmin (σ n))
  have hlower : ∀ᶠ z in 𝓝 x₀, ∀ n,
      5 / 32 ≤ ‖(1 - q (σ n) z) • F n z + q (σ n) z • (1 : Quaternion ℝ)‖ ^ 2 := by
    filter_upwards [hO.mem_nhds hxO] with z hz
    exact fun n => hlow n z hz
  have he : ∀ᶠ z in 𝓝 x₀, ∀ n i,
      d i (F n) z = T i n z - B i z * F n z + F n z * C i (σ n) z := by
    filter_upwards [hO.mem_nhds hxO] with z hz
    exact fun n i => (hF n).2.2 i z hz
  have hjσ : (∀ n, j (σ n) < j₀ (σ n)) ∨
      (∀ n, j₀ (σ n) ≤ j (σ n) ∧ j (σ n) < j₀ (σ n) + L (σ n) ∧
        c (σ n) = (L (σ n) : ℝ)) :=
    hj.imp (fun h n => h (σ n)) (fun h n => h (σ n))
  have hB' (i : Fin 4) : StrongReadAt 3 x₀ (fun _ => B i) :=
    backgroundRow hU hx hUB (B i) (hB i)
  exact both_moving_regions_have_one_and_the_same_scaled_quaternion_read
    (j₀ ∘ σ) (L ∘ σ) (j ∘ σ) (c ∘ σ) (fun n => hL (σ n)) hjσ
    (htop.comp hσ.tendsto_atTop) x₀ (hUB hx) O hO hxO s (hs.mono hδU)
    (fun _ hz => hsU (hδU hz)) (fun i _ => B i) (fun i => C i ∘ σ) T F
    hB' hCσ (fun i => (hT i).1) (fun n => (hF n).2.1)
    ⟨2, by norm_num, hb⟩ hpoint he (fun i => X i ∘ σ) (fun i => (hT i).2)
    (highRows x₀ j₀ L j c hj B C X hdata σ hσ) hlower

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
    (∀ x ∈ U, 0 < ρ x) →
    (∀ n i, ContinuousOn (C i n) U) →
    (∀ n i z, z ∈ U → (B i z).re = 0 ∧ (C i n z).re = 0) →
    ∀ M : ℝ, 0 ≤ M → (∀ n, E₀ U n ≤ M) →
    ∀ c : ℕ → ℝ,
    ((∀ n, c n = 1) ∨ (Tendsto (E₀ U) atTop (𝓝 0) ∧
      Tendsto (fun n => |c n| * E₀ U n) atTop (𝓝 0))) →
    (∀ n, ∀ᵐ z ∂volume.restrict U, ‖w n z * (Y n z)⁻¹‖ ≤ 2) →
    ∀ (j₀ L j : ℕ → ℕ), (∀ n, 0 < L n) →
    ((∀ n, j n < j₀ n) ∨ (∀ n, j₀ n ≤ j n ∧ j n < j₀ n + L n ∧ c n = (L n : ℝ))) → Tendsto L atTop atTop →
    ∀ s : E4 → ℝ, ContDiffOn ℝ ∞ s U →
    MapsTo s U (Ioo (5 / 2 : ℝ) (129 / 32)) →
    ∀ X : Fin 4 → ℕ → E4 → Quaternion ℝ,
    ((∀ n, j₀ n ≤ j n ∧ j n < j₀ n + L n ∧ c n = (L n : ℝ)) →
      (∀ i, StrongReadAt 3 x₀ (X i)) ∧
      (∀ i, StrongReadAt 3 x₀ (fun n z => c n • X i n z)) ∧
      (∀ᶠ z in 𝓝 x₀, ∀ n i, C i n z = B i z + X i n z)) →
    let θ := fun t : ℝ => tailCutoff (25 / 2) (4 * t)
    let global_q := fun (n : ℕ) (t : ℝ) =>
      (∑ i ∈ Finset.range (L n), θ (t - ((j₀ n : ℝ) + (i : ℝ)) + 3)) / (L n : ℝ)
    let q := fun n z => global_q n (s z + (j n : ℝ) - 3)
    let dq := fun (i : Fin 4) n z => fderiv ℝ (q n) z (EuclideanSpace.single i (1 : ℝ))
    let raw := fun n z => w n z * (Y n z)⁻¹
    (∀ n, ∀ᵐ z ∂volume.restrict U,
      5 / 32 ≤ ‖(1 - q n z) • raw n z + q n z • (1 : Quaternion ℝ)‖ ^ 2) →
    ∃ (σ : ℕ → ℕ) (δ : ℝ) (T : Fin 4 → ℕ → E4 → Quaternion ℝ)
      (F : ℕ → E4 → Quaternion ℝ),
      StrictMono σ ∧ 0 < δ ∧ Metric.ball x₀ δ ⊆ U ∧
      (∀ i, StrongReadAt 3 x₀ (T i) ∧
        StrongReadAt 3 x₀ (fun n z => c (σ n) • T i n z)) ∧
      (∀ i n, Continuous (T i n) ∧
        T i n =ᵐ[volume.restrict (Metric.ball x₀ δ)] R i (σ n)) ∧
      (∀ n, F n =ᵐ[volume.restrict (Metric.ball x₀ δ)] (raw (σ n)) ∧
        ContDiffOn ℝ 1 (F n) (Metric.ball x₀ δ) ∧
        ∀ i z, z ∈ Metric.ball x₀ δ →
          d i (F n) z = T i n z - B i z * F n z + F n z * C i (σ n) z) ∧
      (∀ z ∈ Metric.ball x₀ δ, CauchySeq (fun n => F n z)) ∧
      (∀ n, ∀ z ∈ Metric.ball x₀ δ, ‖F n z‖ ≤ 2) ∧
      (∀ i, StrongReadAt 3 x₀ (C i ∘ σ)) ∧
      let X' := fun i => X i ∘ σ
      let q' := q ∘ σ
      let dq' := fun i => dq i ∘ σ
      let V := fun n z => (1 - q' n z) • F n z + q' n z • (1 : Quaternion ℝ)
      let R' := fun i n z =>
        (1 - q' n z) • T i n z - q' n z • X' i n z + dq' i n z • (1 - F n z)
      let l := fun n z => ‖V n z‖⁻¹
      let P := fun n z => l n z • V n z
      let α := fun i n z =>
        -((l n z • (R' i n z - ⟪P n z, R' i n z⟫_ℝ • P n z)) * star (P n z))
      ∃ τ : ℕ → ℕ, StrictMono τ ∧
      StrongWithRowsAt 3 x₀ (P ∘ τ) ∧
      (∀ i, StrongReadAt 3 x₀ (α i ∘ τ)) ∧
      ∀ i, StrongReadAt 3 x₀ (fun n z => c (σ (τ n)) • α i (τ n) z) := one_bad_physical_center_already_gives_the_two_strong_normalized_rows

end KnotHolonomy.ProofExecution20261113.OriginalOneBadPhysicalCenterAlreadyGivesTheTwoStrongNormalizedRows
