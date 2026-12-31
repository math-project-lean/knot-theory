import KnotHolonomy.ProofExecution20261113.OriginalTheFixedRepresentativeNeedsOnlyOneFurtherPhysicalRampAtEachLimitPoint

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
open OriginalTheFixedRepresentativeNeedsOnlyOneFurtherPhysicalRampAtEachLimitPoint

namespace KnotHolonomy.ProofExecution20261113.OriginalTheLastPhysicalStripJoinsItsSignsWithoutChangingTheBoundedRepresentative

theorem the_last_physical_strip_joins_its_signs_without_changing_the_bounded_representative :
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
∀ a : ℕ,
∀ (X Y : Bool → Type) [∀ e, TopologicalSpace (X e)] [∀ e, PreconnectedSpace (X e)]
      [∀ e, MetricSpace (Y e)] [∀ e, CompactSpace (Y e)]
      (ι : ∀ e, X e → Y e), (∀ e, Continuous (ι e)) →
    ∀ (t : ℕ → ℕ) (P : Bool → Type) (τ : ∀ e, X e → ℝ)
      (p₀ : ∀ e, X e → P e) (enc : ∀ e, ℝ × P e → E4),
    (∀ n, 3 ≤ t n) →
    (∀ e, ∃ x y : X e, τ e x = 4 ∧ τ e y = 3 ∧ p₀ e x = p₀ e y) →
    let k := fun n : ℕ => n + a
    let L := fun n => k n + 1
    let idx := fun n => (a, k n)
    let π := fun e (n d : ℕ) (x : X e) => enc e (τ e x + ((t (k n) + d - 3 : ℕ) : ℝ), p₀ e x)
    let w := fun e n d x => g e (idx n) (π e n d x)
    (∀ e : Bool,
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
      StrictMono (fun i => k (σ i)) ∧ (∀ i, a ≤ k (σ i)) ∧
      (∀ e, ε e = 1 ∨ ε e = -1) ∧
      ∀ i e (d : ℕ), d < L (σ i) → ∀ x : X e, ∀ q : ℝ, q ∈ Icc 0 1 →
        let V : Quat := (1 - q) • (ε e • w e (σ i) d x) + q • (1 : Quat)
        5 / 32 ≤ ‖V‖ ^ 2 ∧ ‖V‖ ≤ 2 := by
  intro raw g hg a X Y _ _ _ _ ι hi t P τ p₀ enc ht hend k L idx π w hends
  have hk : StrictMono k := by
    intro i j hij
    change i + a < j + a
    omega
  have hL : StrictMono L := by
    intro i j hij
    exact Nat.succ_lt_succ (hk hij)
  have hj : ∀ e n d, ∃ x y : X e, (w e n d x).re = (w e n (d + 1) y).re := by
    intro e n d
    obtain ⟨x, y, hx, hy, hp⟩ := hend e
    have hshift : t (k n) + (d + 1) - 3 = t (k n) + d - 3 + 1 := by
      have hbase := ht (k n)
      omega
    have htime : τ e x + ((t (k n) + d - 3 : ℕ) : ℝ) =
        τ e y + ((t (k n) + (d + 1) - 3 : ℕ) : ℝ) := by
      rw [hx, hy, hshift, Nat.cast_add, Nat.cast_one]
      ring
    have heq : π e n d x = π e n (d + 1) y := by
      dsimp only [π]
      rw [htime, hp]
    refine ⟨x, y, ?_⟩
    exact congrArg (fun z => (g e (idx n) z).re) heq
  obtain ⟨σ, ε, hσ, he, hsegment⟩ :=
    the_fixed_representative_needs_only_one_further_physical_ramp_at_each_limit_point
      raw g hg X Y ι hi L (fun n => Nat.succ_pos (k n)) hL.tendsto_atTop idx π
      (fun e => ⟨fun n d _ => hj e n d, hends e⟩)
  exact ⟨σ, ε, hσ, hk.comp hσ, fun i => Nat.le_add_left a (σ i), he, hsegment⟩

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
∀ a : ℕ,
∀ (X Y : Bool → Type) [∀ e, TopologicalSpace (X e)] [∀ e, PreconnectedSpace (X e)]
      [∀ e, MetricSpace (Y e)] [∀ e, CompactSpace (Y e)]
      (ι : ∀ e, X e → Y e), (∀ e, Continuous (ι e)) →
    ∀ (t : ℕ → ℕ) (P : Bool → Type) (τ : ∀ e, X e → ℝ)
      (p₀ : ∀ e, X e → P e) (enc : ∀ e, ℝ × P e → E4),
    (∀ n, 3 ≤ t n) →
    (∀ e, ∃ x y : X e, τ e x = 4 ∧ τ e y = 3 ∧ p₀ e x = p₀ e y) →
    let k := fun n : ℕ => n + a
    let L := fun n => k n + 1
    let idx := fun n => (a, k n)
    let π := fun e (n d : ℕ) (x : X e) => enc e (τ e x + ((t (k n) + d - 3 : ℕ) : ℝ), p₀ e x)
    let w := fun e n d x => g e (idx n) (π e n d x)
    (∀ e : Bool,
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
      StrictMono (fun i => k (σ i)) ∧ (∀ i, a ≤ k (σ i)) ∧
      (∀ e, ε e = 1 ∨ ε e = -1) ∧
      ∀ i e (d : ℕ), d < L (σ i) → ∀ x : X e, ∀ q : ℝ, q ∈ Icc 0 1 →
        let V : Quat := (1 - q) • (ε e • w e (σ i) d x) + q • (1 : Quat)
        5 / 32 ≤ ‖V‖ ^ 2 ∧ ‖V‖ ≤ 2 := the_last_physical_strip_joins_its_signs_without_changing_the_bounded_representative

end KnotHolonomy.ProofExecution20261113.OriginalTheLastPhysicalStripJoinsItsSignsWithoutChangingTheBoundedRepresentative
