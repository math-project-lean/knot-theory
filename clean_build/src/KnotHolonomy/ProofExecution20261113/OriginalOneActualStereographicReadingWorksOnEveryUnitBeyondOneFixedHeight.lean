import KnotHolonomy.ProofExecution20261113.OriginalOneBadUnitPerLongSlabWouldAlreadyGiveAFailingDiagonal
import KnotHolonomy.ProofExecution20261113.OriginalTheActualKnotPoleIsOneSmoothChartForTheWholeOpenCylinder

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
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts (StrongReadAt)
open scoped ENNReal
open Set Function Filter Manifold
open scoped _root_.Topology Manifold ContDiff EuclideanSpace
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.Dots.Development
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open Pro002Resume.OriginalEndSmoothMap
open OriginalOneBadUnitPerLongSlabWouldAlreadyGiveAFailingDiagonal
open OriginalTheActualKnotPoleIsOneSmoothChartForTheWholeOpenCylinder
local notation "Quat" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalOneActualStereographicReadingWorksOnEveryUnitBeyondOneFixedHeight

/-- The same representative controls all points of every admissible closed unit
interval beyond a single height. -/
theorem one_actual_stereographic_reading_works_on_every_unit_beyond_one_fixed_height :
  ∀ {K : Representative} {disk : ImmersedDisk K}
      (G : Completion.Geometry disk) (e : Bool),
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Y := EndBase K e
    let F := ℝ × Model 3
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    ∀ J : E4 ≃L[ℝ] F,
    let P := ℝ × Y
    let enc := fun p : P => J.symm (p.1, σ p.2)
    ∀ v : (ℕ × ℕ) → P → Quat,
    ∃ raw g : (ℕ × ℕ) → E4 → Quat,
      (∀ i p, raw i (enc p) = v i p) ∧
      (∀ n : ℕ × ℕ,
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
    let X := ↥(Set.Icc (3 : ℝ) 4) × Y
    let read := fun (j : ℕ) (x : X) => (x.1.val + ((j - 3 : ℕ) : ℝ), x.2)
    ∀ N : ℕ → ℕ,
    let good := fun (a n j : ℕ) (x : X) =>
      1 / 2 ≤ ‖g (a, n) (enc (read j x))‖ ∧ ‖g (a, n) (enc (read j x))‖ ≤ 2
    (∀ a n j : ℕ → ℕ, Tendsto a atTop atTop →
      (∀ k, 3 ≤ a k ∧ a k ≤ n k ∧ a k + 1 ≤ j k ∧ j k + 4 ≤ N (n k)) →
      ∀ x : ℕ → X, (∀ k, ¬ good (a k) (n k) (j k) (x k)) →
      ∃ s' : ℕ → ℕ, StrictMono s' ∧
      ∃ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
        let normal := fun x : E4 => (WithLp.ofLp (split x)).2
        let Z := {x : E4 | normal x = 0}
        ∃ (U T : Set E4), IsOpen U ∧ (0 : E4) ∈ U ∧ U ⊆ T ∧ T ⊆ Ball ∧
        ∃ R₀ : ℝ, 0 < R₀ ∧
        Metric.closedBall (0 : E4) R₀ ⊆
          {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
        ∃ ε : ℝ, |ε| = 1 ∧
        ∃ (H : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ),
          ContDiffOn ℝ ∞ H T ∧ (∀ x ∈ T, (H x).PosDef) ∧
          ContDiffOn ℝ ∞ ρ T ∧ (∀ x ∈ T, 0 < ρ x) ∧
          (∀ i, ContDiffOn ℝ ∞ (B i) T) ∧ (∀ i z, z ∈ T → (B i z).re = 0) ∧
          H 0 = 1 ∧ ρ 0 = 1 ∧
          let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ) (x : E4) =>
            fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
          let D := fun (A : Fin 4 → E4 → Quaternion ℝ)
            (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
              d i v x + B i x * v x - v x * A i x
          (∀ x ∈ T, ∀ i j,
            d i (B j) x - d j (B i) x + B i x * B j x - B j x * B i x = 0) ∧
          ∃ (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
            (Aq : ℕ → Fin 4 → E4 → Quaternion ℝ) (Y : ℕ → E4 → Quaternion ℝ),
          (∀ j, StrongReadAt 3 0 (C j)) ∧
          (∀ n j, ContinuousOn (Aq n j) T ∧ ContinuousOn (C j n) T ∧
            ∀ z ∈ T, (C j n z).re = 0) ∧
          (∀ n, ContDiffOn ℝ 1 (Y n) T ∧ ∀ z ∈ T,
            ‖Y n z‖ = 1 ∧ ∀ j, d j (Y n) z + C j n z * Y n z = Y n z * Aq n j z) ∧
          (∀ n, ∃ a : Fin 4 → Fin 4 → E4 → Quaternion ℝ,
            let R := fun z i j =>
              a i j z - a j i z + Aq n i z * Aq n j z - Aq n j z * Aq n i z
            (∀ O : Set E4, IsOpen O → O ⊆ T →
              ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧
                weakSixLocalDirection O (Aq n j) (a i j) i) ∧
            (∀ᵐ z ∂(volume.restrict T), ∀ p : Fin 6,
              R z (pairFirst p) (pairSecond p) +
                ε • (∑ q : Fin 6, physicalHodgeCoefficient (H z) p q •
                  R z (pairFirst q) (pairSecond q)) = 0)) ∧
          let V := U \ Z
          let μ := (volume : Measure E4).restrict V
          μ = volume.restrict U ∧
          ∃ (W : Set E4) (π₁ : ℕ → E4 → P) (frame : E4 → Quat ≃ₗᵢ[ℝ] Quat),
            IsOpen W ∧ V ⊆ W ∧ W ⊆ U ∧
            (∀ n, ∀ z ∈ W, ContDiffAt ℝ 1 (enc ∘ π₁ n) z ∧
              (fderiv ℝ (enc ∘ π₁ n) z).IsInvertible) ∧
            (∀ u : Quat, ContinuousOn (fun z => frame z u) W) ∧
            (∃ z : ℕ → E4, Tendsto z atTop (𝓝 0) ∧
              ∀ᶠ n in atTop, z n ∈ W ∧
                read (j (s' n)) (x (s' n)) = π₁ n (z n)) ∧
            ∃ (c : ℝ≥0∞) (E : ℕ → ℝ), Tendsto E atTop (𝓝 0) ∧
            ∀ k, ∃ W₁ b' : Lp Quat 2 μ, ∃ R : Fin 4 → Lp Quat 2 μ,
              (⇑W₁ =ᵐ[μ] fun z => frame z (v (a (s' k), n (s' k)) (π₁ k z))) ∧
              (∀ᵐ z ∂μ, ‖b' z‖ = 1) ∧
              ‖W₁ - b'‖ ^ 2 ≤ c.toReal * (125 * E k) ∧
              (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) ≤
                16 * 2 * c.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * E k) ∧
              ∀ φ : E4 → Quat, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
              (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂μ) +
                (∫ x, ⟪W₁ x, D (Aq k) i φ x⟫_ℝ ∂μ) = 0) ∧
              (∫ x, ∑ i, ∑ j, (ρ x * (H x)⁻¹ j i) *
                ⟪R i x, D (Aq k) j φ x⟫_ℝ ∂μ) = 0) →
    ∃ a₀ : ℕ, 3 ≤ a₀ ∧ ∀ a ≥ a₀, ∀ n ≥ a, ∀ j : ℕ, a + 1 ≤ j → j + 4 ≤ N n →
      (∀ x : X, good a n j x) ∧
      ∀ t : ℝ, (j : ℝ) ≤ t → t ≤ (j : ℝ) + 1 → ∀ y : Y,
        1 / 2 ≤ ‖g (a, n) (enc (t, y))‖ ∧ ‖g (a, n) (enc (t, y))‖ ≤ 2 := by
  intro K disk G e
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro Y F σ J P enc v
  have hσ : Function.Injective σ :=
    (the_actual_knot_pole_is_one_smooth_chart_for_the_whole_open_cylinder G e).1
  have hinj : Function.Injective enc := by
    intro p q hpq
    have hp : (p.1, σ p.2) = (q.1, σ q.2) := J.symm.injective hpq
    exact Prod.ext (Prod.mk.inj hp).1 (hσ (Prod.mk.inj hp).2)
  obtain ⟨raw, g, hraw, hg, hdiag⟩ :=
    one_bad_unit_per_long_slab_would_already_give_a_failing_diagonal P enc v hinj
  refine ⟨raw, g, hraw, hg, ?_⟩
  intro X read N good hgeom
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hdiag X N read hgeom)
  refine ⟨max 3 b, le_max_left _ _, ?_⟩
  intro a ha n hn j hj hN
  have hall : ∀ x : X, good a n j x :=
    hb a ((le_max_right _ _).trans ha) n hn j hj hN
  refine ⟨hall, ?_⟩
  intro t ht ht' y
  have hj₃ : 3 ≤ j := by omega
  have hcast : ((j - 3 : ℕ) : ℝ) = (j : ℝ) - 3 := by
    rw [Nat.cast_sub hj₃, Nat.cast_ofNat]
  have hmem : t - ((j - 3 : ℕ) : ℝ) ∈ Set.Icc (3 : ℝ) 4 := by
    rw [hcast]
    constructor <;> linarith
  let x : X := (⟨_, hmem⟩, y)
  have hread : read j x = (t, y) :=
    Prod.ext (sub_add_cancel t ((j - 3 : ℕ) : ℝ)) rfl
  have hval : 1 / 2 ≤ ‖g (a, n) (enc (read j x))‖ ∧
      ‖g (a, n) (enc (read j x))‖ ≤ 2 := hall x
  rw [hread] at hval
  exact hval

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K}
      (G : Completion.Geometry disk) (e : Bool),
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Y := EndBase K e
    let F := ℝ × Model 3
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    ∀ J : E4 ≃L[ℝ] F,
    let P := ℝ × Y
    let enc := fun p : P => J.symm (p.1, σ p.2)
    ∀ v : (ℕ × ℕ) → P → Quat,
    ∃ raw g : (ℕ × ℕ) → E4 → Quat,
      (∀ i p, raw i (enc p) = v i p) ∧
      (∀ n : ℕ × ℕ,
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
    let X := ↥(Set.Icc (3 : ℝ) 4) × Y
    let read := fun (j : ℕ) (x : X) => (x.1.val + ((j - 3 : ℕ) : ℝ), x.2)
    ∀ N : ℕ → ℕ,
    let good := fun (a n j : ℕ) (x : X) =>
      1 / 2 ≤ ‖g (a, n) (enc (read j x))‖ ∧ ‖g (a, n) (enc (read j x))‖ ≤ 2
    (∀ a n j : ℕ → ℕ, Tendsto a atTop atTop →
      (∀ k, 3 ≤ a k ∧ a k ≤ n k ∧ a k + 1 ≤ j k ∧ j k + 4 ≤ N (n k)) →
      ∀ x : ℕ → X, (∀ k, ¬ good (a k) (n k) (j k) (x k)) →
      ∃ s' : ℕ → ℕ, StrictMono s' ∧
      ∃ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
        let normal := fun x : E4 => (WithLp.ofLp (split x)).2
        let Z := {x : E4 | normal x = 0}
        ∃ (U T : Set E4), IsOpen U ∧ (0 : E4) ∈ U ∧ U ⊆ T ∧ T ⊆ Ball ∧
        ∃ R₀ : ℝ, 0 < R₀ ∧
        Metric.closedBall (0 : E4) R₀ ⊆
          {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
        ∃ ε : ℝ, |ε| = 1 ∧
        ∃ (H : E4 → Gram) (ρ : E4 → ℝ) (B : Fin 4 → E4 → Quaternion ℝ),
          ContDiffOn ℝ ∞ H T ∧ (∀ x ∈ T, (H x).PosDef) ∧
          ContDiffOn ℝ ∞ ρ T ∧ (∀ x ∈ T, 0 < ρ x) ∧
          (∀ i, ContDiffOn ℝ ∞ (B i) T) ∧ (∀ i z, z ∈ T → (B i z).re = 0) ∧
          H 0 = 1 ∧ ρ 0 = 1 ∧
          let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ) (x : E4) =>
            fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
          let D := fun (A : Fin 4 → E4 → Quaternion ℝ)
            (i : Fin 4) (v : E4 → Quaternion ℝ) x =>
              d i v x + B i x * v x - v x * A i x
          (∀ x ∈ T, ∀ i j,
            d i (B j) x - d j (B i) x + B i x * B j x - B j x * B i x = 0) ∧
          ∃ (C : Fin 4 → ℕ → E4 → Quaternion ℝ)
            (Aq : ℕ → Fin 4 → E4 → Quaternion ℝ) (Y : ℕ → E4 → Quaternion ℝ),
          (∀ j, StrongReadAt 3 0 (C j)) ∧
          (∀ n j, ContinuousOn (Aq n j) T ∧ ContinuousOn (C j n) T ∧
            ∀ z ∈ T, (C j n z).re = 0) ∧
          (∀ n, ContDiffOn ℝ 1 (Y n) T ∧ ∀ z ∈ T,
            ‖Y n z‖ = 1 ∧ ∀ j, d j (Y n) z + C j n z * Y n z = Y n z * Aq n j z) ∧
          (∀ n, ∃ a : Fin 4 → Fin 4 → E4 → Quaternion ℝ,
            let R := fun z i j =>
              a i j z - a j i z + Aq n i z * Aq n j z - Aq n j z * Aq n i z
            (∀ O : Set E4, IsOpen O → O ⊆ T →
              ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧
                weakSixLocalDirection O (Aq n j) (a i j) i) ∧
            (∀ᵐ z ∂(volume.restrict T), ∀ p : Fin 6,
              R z (pairFirst p) (pairSecond p) +
                ε • (∑ q : Fin 6, physicalHodgeCoefficient (H z) p q •
                  R z (pairFirst q) (pairSecond q)) = 0)) ∧
          let V := U \ Z
          let μ := (volume : Measure E4).restrict V
          μ = volume.restrict U ∧
          ∃ (W : Set E4) (π₁ : ℕ → E4 → P) (frame : E4 → Quat ≃ₗᵢ[ℝ] Quat),
            IsOpen W ∧ V ⊆ W ∧ W ⊆ U ∧
            (∀ n, ∀ z ∈ W, ContDiffAt ℝ 1 (enc ∘ π₁ n) z ∧
              (fderiv ℝ (enc ∘ π₁ n) z).IsInvertible) ∧
            (∀ u : Quat, ContinuousOn (fun z => frame z u) W) ∧
            (∃ z : ℕ → E4, Tendsto z atTop (𝓝 0) ∧
              ∀ᶠ n in atTop, z n ∈ W ∧
                read (j (s' n)) (x (s' n)) = π₁ n (z n)) ∧
            ∃ (c : ℝ≥0∞) (E : ℕ → ℝ), Tendsto E atTop (𝓝 0) ∧
            ∀ k, ∃ W₁ b' : Lp Quat 2 μ, ∃ R : Fin 4 → Lp Quat 2 μ,
              (⇑W₁ =ᵐ[μ] fun z => frame z (v (a (s' k), n (s' k)) (π₁ k z))) ∧
              (∀ᵐ z ∂μ, ‖b' z‖ = 1) ∧
              ‖W₁ - b'‖ ^ 2 ≤ c.toReal * (125 * E k) ∧
              (∑ i, (eLpNorm (⇑(R i)) 2 (volume.restrict U)).toReal) ≤
                16 * 2 * c.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * E k) ∧
              ∀ φ : E4 → Quat, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
              (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂μ) +
                (∫ x, ⟪W₁ x, D (Aq k) i φ x⟫_ℝ ∂μ) = 0) ∧
              (∫ x, ∑ i, ∑ j, (ρ x * (H x)⁻¹ j i) *
                ⟪R i x, D (Aq k) j φ x⟫_ℝ ∂μ) = 0) →
    ∃ a₀ : ℕ, 3 ≤ a₀ ∧ ∀ a ≥ a₀, ∀ n ≥ a, ∀ j : ℕ, a + 1 ≤ j → j + 4 ≤ N n →
      (∀ x : X, good a n j x) ∧
      ∀ t : ℝ, (j : ℝ) ≤ t → t ≤ (j : ℝ) + 1 → ∀ y : Y,
        1 / 2 ≤ ‖g (a, n) (enc (t, y))‖ ∧ ‖g (a, n) (enc (t, y))‖ ≤ 2 := one_actual_stereographic_reading_works_on_every_unit_beyond_one_fixed_height

end KnotHolonomy.ProofExecution20261113.OriginalOneActualStereographicReadingWorksOnEveryUnitBeyondOneFixedHeight
