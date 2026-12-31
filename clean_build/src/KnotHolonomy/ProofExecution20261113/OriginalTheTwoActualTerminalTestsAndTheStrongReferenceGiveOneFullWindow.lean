import KnotHolonomy.ProofExecution20261113.OriginalOneTerminalProjectionGivesBothVanishingReadsAndTheSameTests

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
open OriginalOneTerminalProjectionGivesBothVanishingReadsAndTheSameTests

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualTerminalTestsAndTheStrongReferenceGiveOneFullWindow

theorem the_two_actual_terminal_tests_and_the_strong_reference_give_one_full_window :
∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
    (U T W : Set E4) (R₀ ε : ℝ)
    (G : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quat)
    (A : ℕ → Fin 4 → E4 → Quat) (l : ℕ → ℕ) (C Emax : ℝ)
    (E : ℕ → ℝ) (obs : ℕ → E4 → Quat),
    let x₀ := (0 : E4)
    let normal := fun x : E4 => (WithLp.ofLp (split x)).2
    let Z := {x : E4 | normal x = 0}
    let V := U \ Z
    let D₁ := fun i n z => A n i z - B i z
    let Cref := fun i n z => B i z + D₁ i n z
    let Aref := fun n i => Cref i n
    let μ := volume.restrict V
    let Z₁ := Lp Quat 2 μ
    let L := fun n => ((l n + 1 : ℕ) : ℝ)
    let d₀ := fun (i : Fin 4) (v : E4 → Quat) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
    let D := fun (C E : Fin 4 → E4 → Quat)
      (i : Fin 4) (v : E4 → Quat) x =>
        d₀ i v x + E i x * v x - v x * C i x
    let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
    let J := fun (z : Fin 4 → Fin 4 → E4 → Quat)
      (C : Fin 4 → E4 → Quat)
      (x : E4) (i j : Fin 4) =>
        z i j x - z j i x + C i x * C j x - C j x * C i x
    IsOpen U → x₀ ∈ U → U ⊆ T → T ⊆ Ball → 0 < R₀ →
    Metric.closedBall x₀ R₀ ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    |ε| = 1 →
    ContDiffOn ℝ ∞ G T → (∀ x ∈ T, (G x).PosDef) →
    ContDiffOn ℝ ∞ ρ T → (∀ x ∈ T, 0 < ρ x) →
    (∀ i, ContDiffOn ℝ ∞ (B i) T) → (∀ i z, z ∈ T → (B i z).re = 0) →
    G x₀ = 1 → ρ x₀ = 1 →
    (∀ x ∈ T, ∀ i j, J (fun i j => d₀ i (B j)) B x i j = 0) →
    (∀ n j, ContinuousOn (A n j) T) →
    (∀ n j, Cref j n = A n j) →
    (∀ n j z, z ∈ U → (Cref j n z).re = 0) →
    (∀ j, StrongReadAt 3 x₀ (Cref j)) →
    (∀ i, StrongReadAt 3 x₀ (fun n z => (L n ^ 2) • D₁ i n z)) →
    (∀ n, ∃ a : Fin 4 → Fin 4 → E4 → Quat,
      (∀ O : Set E4, IsOpen O → O ⊆ T →
        ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧
          weakSixLocalDirection O (A n j) (a i j) i) ∧
      (∀ᵐ x ∂volume.restrict T, ∀ p : Fin 6,
        J a (A n) x (pairFirst p) (pairSecond p) +
          ε • (∑ q : Fin 6, physicalHodgeCoefficient (G x) p q •
            J a (A n) x (pairFirst q) (pairSecond q)) = 0)) →
    V ⊆ W → W ⊆ U → volume.restrict V = volume.restrict U →
    (∀ n, n ≤ l n) → 0 ≤ C → 0 ≤ Emax → (∀ n, E n ≤ Emax) →
    (∀ n, ∃ w : Z₁, ∃ R : Fin 4 → Z₁,
      (⇑w =ᵐ[μ] obs n) ∧
      (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) = (∑ i, ‖R i‖) ∧
      L n * (∑ i, ‖(L n ^ 2) • R i‖) ≤ C * Real.sqrt (25 * E n) ∧
      (∀ φ : E4 → Quat,
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
        (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂μ) +
          (∫ x, ⟪w x, D (A n) B i φ x⟫_ℝ ∂μ) = 0) ∧
        (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪R i x, D (A n) B j φ x⟫_ℝ ∂μ) = 0)) →
    ∃ (_b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
      (_coord : (Fin 2 × Fin 2) ≃ Fin 4)
      (r' : ℕ → Fin 4 → E4 → Quat)
      (a : ℕ → Fin 4 → Fin 4 → E4 → Quat)
      (w₀ : ℕ → E4 → Quat),
      let E₀ := fun (W : Set E4) n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ball ∧ 0 < R₀ ∧
      Metric.closedBall x₀ R₀ ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
      |ε| = 1 ∧
      ContDiffOn ℝ ∞ G U ∧ (∀ x ∈ U, (G x).PosDef) ∧
      ContDiffOn ℝ ∞ ρ U ∧ (∀ i, ContDiffOn ℝ ∞ (B i) U) ∧
      G x₀ = 1 ∧ ρ x₀ = 1 ∧
      (∀ x ∈ U, ∀ i j, J (fun i j => d₀ i (B j)) B x i j = 0) ∧
      (∀ j, StrongReadAt 3 x₀ (Cref j)) ∧
      (∀ i, StrongReadAt 3 x₀ (fun n z => (L n ^ 2) • D₁ i n z)) ∧
      (∀ n,
            (∀ i, MemLp (r' n i) 2 (volume.restrict U)) ∧
            (∀ O : Set E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
              ∀ i j, MemLp (a n i j) 2 (volume.restrict O) ∧
                weakSixLocalDirection O (Aref n j) (a n i j) i) ∧
            (∀ᵐ x ∂μ, ∀ k : Fin 3,
              J (a n) (Aref n) x (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
                ε • (∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q •
                  J (a n) (Aref n) x (pairFirst q) (pairSecond q)) = 0) ∧
            (∀ i, ContinuousOn (Aref n i) V) ∧
            MemLp (w₀ n) 2 μ ∧
            (∀ φ : E4 → Quat,
              ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
              (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
                (∫ x, ⟪w₀ n x, D (Aref n) B i φ x⟫_ℝ ∂μ) = 0) ∧
              (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, D (Aref n) B j φ x⟫_ℝ ∂μ) = 0)) ∧
        (∀ x ∈ U, 0 < ρ x) ∧
        (∀ n i, ContinuousOn (Cref i n) U) ∧
        (∀ n i z, z ∈ U → (B i z).re = 0 ∧ (Cref i n z).re = 0) ∧
      Tendsto (E₀ U) atTop (𝓝 0) ∧
      Tendsto (fun n => |(L n ^ 2)| * E₀ U n) atTop (𝓝 0) ∧
      (∀ n, w₀ n =ᵐ[volume.restrict W] obs n) := by
  intro split U T W R₀ ε G ρ B A l C Emax E obs
    x₀ normal Z V D₁ Cref Aref μ Z₁ L d₀ D g₀ J
    hU hzero hUT hT hR hbox hε hG hpos hρ hρpos hB him hG₀ hρ₀ hflat
    hcont hCA hreal hstrong hscaled hweak hVW hWU hfull hl hC hmax hE hproj
  obtain ⟨r', w₀, hread, hsmall, hsmall₂⟩ :=
    one_terminal_projection_gives_both_vanishing_reads_and_the_same_tests
      U V W hVW hWU hfull l hl C Emax hC hmax E hE G ρ B A obs hproj
  choose a ha using hweak
  have hVT : V ⊆ T := fun _ hz => hUT hz.1
  have hμ : μ ≤ volume.restrict T := Measure.restrict_mono hVT le_rfl
  have heq (n : ℕ) : Aref n = A n := funext (hCA n)
  have hrank : Module.finrank ℝ (Quaternion ℝ) = 4 :=
    Quaternion.finrank_eq_four (R := ℝ)
  let b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ) :=
    (stdOrthonormalBasis ℝ (Quaternion ℝ)).reindex (finCongr hrank)
  refine ⟨b, finProdFinEquiv, r', a, w₀, ?_⟩
  intro E₀
  refine ⟨hU, hzero, hUT.trans hT, hR, hbox, hε, hG.mono hUT,
    fun x hx => hpos x (hUT hx), hρ.mono hUT, fun i => (hB i).mono hUT,
    hG₀, hρ₀, fun x hx => hflat x (hUT hx), hstrong, hscaled, ?_,
    fun x hx => hρpos x (hUT hx), ?_, ?_, hsmall, hsmall₂,
    fun n => (hread n).2.2.1⟩
  · intro n
    rw [heq n]
    obtain ⟨hr, hw, _, htests⟩ := hread n
    refine ⟨hr, ?_, ?_, fun i => (hcont n i).mono hVT, hw, htests⟩
    · intro O hO _hcompact hsub
      have hOT : O ⊆ T := fun _ hx => hVT (hsub (subset_closure hx))
      exact (ha n).1 O hO hOT
    · filter_upwards [ae_mono hμ (ha n).2] with x hx
      exact fun k => hx (firstPairs k)
  · intro n i
    rw [hCA n i]
    exact (hcont n i).mono hUT
  · intro n i z hz
    exact ⟨him i z (hUT hz), hreal n i z hz⟩

private theorem checkedExpected :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
    (U T W : Set E4) (R₀ ε : ℝ)
    (G : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quat)
    (A : ℕ → Fin 4 → E4 → Quat) (l : ℕ → ℕ) (C Emax : ℝ)
    (E : ℕ → ℝ) (obs : ℕ → E4 → Quat),
    let x₀ := (0 : E4)
    let normal := fun x : E4 => (WithLp.ofLp (split x)).2
    let Z := {x : E4 | normal x = 0}
    let V := U \ Z
    let D₁ := fun i n z => A n i z - B i z
    let Cref := fun i n z => B i z + D₁ i n z
    let Aref := fun n i => Cref i n
    let μ := volume.restrict V
    let Z₁ := Lp Quat 2 μ
    let L := fun n => ((l n + 1 : ℕ) : ℝ)
    let d₀ := fun (i : Fin 4) (v : E4 → Quat) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
    let D := fun (C E : Fin 4 → E4 → Quat)
      (i : Fin 4) (v : E4 → Quat) x =>
        d₀ i v x + E i x * v x - v x * C i x
    let g₀ := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
    let J := fun (z : Fin 4 → Fin 4 → E4 → Quat)
      (C : Fin 4 → E4 → Quat)
      (x : E4) (i j : Fin 4) =>
        z i j x - z j i x + C i x * C j x - C j x * C i x
    IsOpen U → x₀ ∈ U → U ⊆ T → T ⊆ Ball → 0 < R₀ →
    Metric.closedBall x₀ R₀ ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    |ε| = 1 →
    ContDiffOn ℝ ∞ G T → (∀ x ∈ T, (G x).PosDef) →
    ContDiffOn ℝ ∞ ρ T → (∀ x ∈ T, 0 < ρ x) →
    (∀ i, ContDiffOn ℝ ∞ (B i) T) → (∀ i z, z ∈ T → (B i z).re = 0) →
    G x₀ = 1 → ρ x₀ = 1 →
    (∀ x ∈ T, ∀ i j, J (fun i j => d₀ i (B j)) B x i j = 0) →
    (∀ n j, ContinuousOn (A n j) T) →
    (∀ n j, Cref j n = A n j) →
    (∀ n j z, z ∈ U → (Cref j n z).re = 0) →
    (∀ j, StrongReadAt 3 x₀ (Cref j)) →
    (∀ i, StrongReadAt 3 x₀ (fun n z => (L n ^ 2) • D₁ i n z)) →
    (∀ n, ∃ a : Fin 4 → Fin 4 → E4 → Quat,
      (∀ O : Set E4, IsOpen O → O ⊆ T →
        ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧
          weakSixLocalDirection O (A n j) (a i j) i) ∧
      (∀ᵐ x ∂volume.restrict T, ∀ p : Fin 6,
        J a (A n) x (pairFirst p) (pairSecond p) +
          ε • (∑ q : Fin 6, physicalHodgeCoefficient (G x) p q •
            J a (A n) x (pairFirst q) (pairSecond q)) = 0)) →
    V ⊆ W → W ⊆ U → volume.restrict V = volume.restrict U →
    (∀ n, n ≤ l n) → 0 ≤ C → 0 ≤ Emax → (∀ n, E n ≤ Emax) →
    (∀ n, ∃ w : Z₁, ∃ R : Fin 4 → Z₁,
      (⇑w =ᵐ[μ] obs n) ∧
      (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) = (∑ i, ‖R i‖) ∧
      L n * (∑ i, ‖(L n ^ 2) • R i‖) ≤ C * Real.sqrt (25 * E n) ∧
      (∀ φ : E4 → Quat,
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
        (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂μ) +
          (∫ x, ⟪w x, D (A n) B i φ x⟫_ℝ ∂μ) = 0) ∧
        (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪R i x, D (A n) B j φ x⟫_ℝ ∂μ) = 0)) →
    ∃ (_b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
      (_coord : (Fin 2 × Fin 2) ≃ Fin 4)
      (r' : ℕ → Fin 4 → E4 → Quat)
      (a : ℕ → Fin 4 → Fin 4 → E4 → Quat)
      (w₀ : ℕ → E4 → Quat),
      let E₀ := fun (W : Set E4) n => ∑ i, (eLpNorm (r' n i) 2 (volume.restrict W)).toReal
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ Ball ∧ 0 < R₀ ∧
      Metric.closedBall x₀ R₀ ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
      |ε| = 1 ∧
      ContDiffOn ℝ ∞ G U ∧ (∀ x ∈ U, (G x).PosDef) ∧
      ContDiffOn ℝ ∞ ρ U ∧ (∀ i, ContDiffOn ℝ ∞ (B i) U) ∧
      G x₀ = 1 ∧ ρ x₀ = 1 ∧
      (∀ x ∈ U, ∀ i j, J (fun i j => d₀ i (B j)) B x i j = 0) ∧
      (∀ j, StrongReadAt 3 x₀ (Cref j)) ∧
      (∀ i, StrongReadAt 3 x₀ (fun n z => (L n ^ 2) • D₁ i n z)) ∧
      (∀ n,
            (∀ i, MemLp (r' n i) 2 (volume.restrict U)) ∧
            (∀ O : Set E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
              ∀ i j, MemLp (a n i j) 2 (volume.restrict O) ∧
                weakSixLocalDirection O (Aref n j) (a n i j) i) ∧
            (∀ᵐ x ∂μ, ∀ k : Fin 3,
              J (a n) (Aref n) x (pairFirst (firstPairs k)) (pairSecond (firstPairs k)) +
                ε • (∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q •
                  J (a n) (Aref n) x (pairFirst q) (pairSecond q)) = 0) ∧
            (∀ i, ContinuousOn (Aref n i) V) ∧
            MemLp (w₀ n) 2 μ ∧
            (∀ φ : E4 → Quat,
              ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
              (∀ i, (∫ x, ⟪r' n i x, φ x⟫_ℝ ∂μ) +
                (∫ x, ⟪w₀ n x, D (Aref n) B i φ x⟫_ℝ ∂μ) = 0) ∧
              (∫ x, ∑ i, ∑ j, g₀ i j x * ⟪r' n i x, D (Aref n) B j φ x⟫_ℝ ∂μ) = 0)) ∧
        (∀ x ∈ U, 0 < ρ x) ∧
        (∀ n i, ContinuousOn (Cref i n) U) ∧
        (∀ n i z, z ∈ U → (B i z).re = 0 ∧ (Cref i n z).re = 0) ∧
      Tendsto (E₀ U) atTop (𝓝 0) ∧
      Tendsto (fun n => |(L n ^ 2)| * E₀ U n) atTop (𝓝 0) ∧
      (∀ n, w₀ n =ᵐ[volume.restrict W] obs n) := the_two_actual_terminal_tests_and_the_strong_reference_give_one_full_window

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualTerminalTestsAndTheStrongReferenceGiveOneFullWindow
