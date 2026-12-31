import KnotHolonomy.ProofExecution20261113.OriginalAllThreeStrongRowsSupplyOneWindowForTheOffAxisTest
import KnotHolonomy.ProofExecution20261113.OriginalTheOffAxisTestAndTheUnitComparisonGiveTheSameInteriorBudget

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 580000000
set_option maxRecDepth 134000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory Filter
open scoped _root_.Topology ContDiff InnerProductSpace BigOperators Classical
open KnotHolonomy.ProofExecution20261113
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
local notation "E4" => EuclideanSpace ℝ (Fin 4)

namespace KnotHolonomy.ProofExecution20261113.OriginalOneActualOffAxisFirstTestRecoversTheGaugeWithoutUnitComparison

open private threeRows smallWindow restrictTest from
  KnotHolonomy.ProofExecution20261113.OriginalAllThreeStrongRowsSupplyOneWindowForTheOffAxisTest
open private recover_one from
  KnotHolonomy.ProofExecution20261113.OriginalTheOffAxisTestAndTheUnitComparisonGiveTheSameInteriorBudget

/-- Use the very same radius for every sample. No comparison sequence
is needed to extend the distributional equation across the axis. -/
private theorem recoverFamily :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
    let Z := {z : E4 | (WithLp.ofLp (split z)).2 = 0}
    ∀ U : Set E4, IsOpen U → U ⊆ Metric.ball (0 : E4) 1 →
      ∀ x ∈ U,
      let O := U \ Z
      let ν := (volume : Measure E4).restrict O
      ∀ (B C T : Fin 4 → ℕ → E4 → Quaternion ℝ) (W : ℕ → E4 → Quaternion ℝ),
        (∀ i, StrongReadAt 3 x (B i)) →
        (∀ i, StrongReadAt 3 x (C i)) →
        (∀ i, StrongReadAt 3 x (T i)) →
        (∀ n i z, z ∈ U → (B i n z).re = 0 ∧ (C i n z).re = 0) →
        (∀ n, MemLp (W n) 2 ν) →
        let d := fun (i : Fin 4) (φ : E4 → Quaternion ℝ) (z : E4) =>
          fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ))
        let D := fun n i φ z => d i φ z + B i n z * φ z - φ z * C i n z
        (∀ n (φ : E4 → Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
          ∀ i, (∫ z, ⟪T i n z, φ z⟫_ℝ ∂ν) + (∫ z, ⟪W n z, D n i φ z⟫_ℝ ∂ν) = 0) →
        ∃ δ : ℝ, 0 < δ ∧ Metric.ball x δ ⊆ U ∧
          ∃ F : ℕ → E4 → Quaternion ℝ, ∀ n,
            F n =ᵐ[volume.restrict (Metric.ball x δ)] W n ∧
            ContDiffOn ℝ 1 (F n) (Metric.ball x δ) ∧
            ∀ i z, z ∈ Metric.ball x δ →
              fderiv ℝ (F n) z (EuclideanSpace.single i (1 : ℝ)) =
                T i n z - B i n z * F n z + F n z * C i n z := by
  intro split Z U hU hUB x hx O ν B C T W hB hC hT hre hm d D htest
  obtain ⟨L, hL, hp⟩ := threeRows hB hC hT
  obtain ⟨V, hv, hvu, hall, r, hr, hsmall, hclosed⟩ :=
    smallWindow (hU.mem_nhds hx) _ hp L hL
  have hsub : V \ Z ⊆ O := fun _ hz => ⟨hvu hz.1, hz.2⟩
  have hle : (volume : Measure E4).restrict (V \ Z) ≤ ν :=
    Measure.restrict_mono hsub le_rfl
  have hlocal := restrictTest hsub B C T W htest
  have hcont (n : ℕ) (i : Fin 4) :
      ContinuousOn (B i n) V ∧ ContinuousOn (C i n) V ∧ ContinuousOn (T i n) V := by
    exact ⟨fun z hz => (hall z hz n i).1.continuousWithinAt,
      fun z hz => (hall z hz n i).2.1.continuousWithinAt,
      fun z hz => (hall z hz n i).2.2.1.continuousWithinAt⟩
  have hcoeff (n : ℕ) (i : Fin 4) (z : E4) (hz : z ∈ V) :
      (B i n z).re = 0 ∧ (C i n z).re = 0 ∧
        ‖B i n z‖ ≤ L ∧ ‖C i n z‖ ≤ L ∧ ‖T i n z‖ ≤ L := by
    obtain ⟨hb, hc⟩ := hre n i z (hvu hz)
    exact ⟨hb, hc, (hall z hz n i).2.2.2⟩
  have hball : Metric.ball x (2 * r) ⊆ V :=
    (Metric.ball_subset_ball (by linarith only [hr] : 2 * r ≤ 4 * r)).trans
      (Metric.ball_subset_closedBall.trans hclosed)
  have hone (n : ℕ) :
      ∃ P : E4 → Quaternion ℝ,
        P =ᵐ[volume.restrict (Metric.ball x (2 * r))] W n ∧
        ContDiffOn ℝ 1 P (Metric.ball x (2 * r)) ∧
        ∀ i z, z ∈ Metric.ball x (2 * r) →
          fderiv ℝ P z (EuclideanSpace.single i (1 : ℝ)) =
            T i n z - B i n z * P z + P z * C i n z :=
    (recover_one split V hv (hvu.trans hUB) x r L hr hL hsmall hclosed
      (fun i => B i n) (fun i => C i n) (fun i => T i n) (W n)
      (hcont n) (hcoeff n) ((hm n).mono_measure hle) (hlocal n)).2
  choose F hF using hone
  exact ⟨2 * r, by positivity, hball.trans hvu, F, hF⟩

/-- Reindex the weak jets themselves, so that the zeroth slot continues
to represent the selected pointwise reading. -/
private theorem reindexReading {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {x : E4} {f : ℕ → E4 → E} {σ : ℕ → ℕ}
    (hσ : StrictMono σ) (hf : StrongReadAt k x f) :
    StrongReadAt k x (fun n z => f (σ n) z) := by
  intro L
  obtain ⟨R, hr, hball, hc, ⟨b, hb, hnorm⟩, hpoint, a, ha, hwords⟩ := hf L
  refine ⟨R, hr, hball, fun n => hc (σ n), ⟨b, hb, fun n => hnorm (σ n)⟩,
    ?_, fun n => a (σ n), fun n => ha (σ n), ?_⟩
  · intro z hz
    exact (hpoint z hz).comp_tendsto hσ.tendsto_atTop
  · intro l hl
    exact (hwords l hl).comp_tendsto hσ.tendsto_atTop

/-- Only the residual term in the weak test is replaced. In particular
the differential equation on the full ball uses the strong reading. -/
theorem one_actual_off_axis_first_test_recovers_the_gauge_without_unit_comparison :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
    let Z := {z : E4 | (WithLp.ofLp (split z)).2 = 0}
    ∀ U : Set E4, IsOpen U → U ⊆ Metric.ball (0 : E4) 1 →
      ∀ x ∈ U,
      let O := U \ Z
      let ν := (volume : Measure E4).restrict O
      ∀ (B C T T' : Fin 4 → ℕ → E4 → Quaternion ℝ) (σ : ℕ → ℕ)
        (W : ℕ → E4 → Quaternion ℝ),
        StrictMono σ →
        (∀ i, StrongReadAt 3 x (B i)) →
        (∀ i, StrongReadAt 3 x (C i)) →
        (∀ i, StrongReadAt 3 x (T' i)) →
        (∀ i n, T' i n =ᵐ[ν] T i n) →
        (∀ n i z, z ∈ U → (B i n z).re = 0 ∧ (C i n z).re = 0) →
        (∀ n, MemLp (W n) 2 ν) →
        let d := fun (i : Fin 4) (φ : E4 → Quaternion ℝ) (z : E4) =>
          fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ))
        let D := fun n i φ z => d i φ z + B i (σ n) z * φ z - φ z * C i (σ n) z
        (∀ n (φ : E4 → Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
          ∀ i, (∫ z, ⟪T i n z, φ z⟫_ℝ ∂ν) + (∫ z, ⟪W n z, D n i φ z⟫_ℝ ∂ν) = 0) →
        ∃ δ : ℝ, 0 < δ ∧ Metric.ball x δ ⊆ U ∧
          ∃ F : ℕ → E4 → Quaternion ℝ, ∀ n,
            F n =ᵐ[volume.restrict (Metric.ball x δ)] W n ∧
            ContDiffOn ℝ 1 (F n) (Metric.ball x δ) ∧
            ∀ i z, z ∈ Metric.ball x δ →
              fderiv ℝ (F n) z (EuclideanSpace.single i (1 : ℝ)) =
                T' i n z - B i (σ n) z * F n z + F n z * C i (σ n) z := by
  intro split Z U hU hUB x hx O ν B C T T' σ W hσ hB hC hT' heq hre hm d D htest
  refine recoverFamily split U hU hUB x hx
    (fun i n => B i (σ n)) (fun i n => C i (σ n)) T' W
    (fun i => reindexReading hσ (hB i)) (fun i => reindexReading hσ (hC i))
    hT' (fun n => hre (σ n)) hm ?_
  intro n φ hφ hk hs i
  have hfirst : (∫ z, ⟪T' i n z, φ z⟫_ℝ ∂ν) = (∫ z, ⟪T i n z, φ z⟫_ℝ ∂ν) := by
    apply integral_congr_ae
    filter_upwards [heq i n] with z hz
    exact congrArg (fun q => ⟪q, φ z⟫_ℝ) hz
  exact (congrArg (fun a : ℝ => a + ∫ z, ⟪W n z, D n i φ z⟫_ℝ ∂ν) hfirst).trans
    (htest n φ hφ hk hs i)

private theorem checkedExpected :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
    let Z := {z : E4 | (WithLp.ofLp (split z)).2 = 0}
    ∀ U : Set E4, IsOpen U → U ⊆ Metric.ball (0 : E4) 1 →
      ∀ x ∈ U,
      let O := U \ Z
      let ν := (volume : Measure E4).restrict O
      ∀ (B C T T' : Fin 4 → ℕ → E4 → Quaternion ℝ) (σ : ℕ → ℕ)
        (W : ℕ → E4 → Quaternion ℝ),
        StrictMono σ →
        (∀ i, StrongReadAt 3 x (B i)) →
        (∀ i, StrongReadAt 3 x (C i)) →
        (∀ i, StrongReadAt 3 x (T' i)) →
        (∀ i n, T' i n =ᵐ[ν] T i n) →
        (∀ n i z, z ∈ U → (B i n z).re = 0 ∧ (C i n z).re = 0) →
        (∀ n, MemLp (W n) 2 ν) →
        let d := fun (i : Fin 4) (φ : E4 → Quaternion ℝ) (z : E4) =>
          fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ))
        let D := fun n i φ z => d i φ z + B i (σ n) z * φ z - φ z * C i (σ n) z
        (∀ n (φ : E4 → Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
          ∀ i, (∫ z, ⟪T i n z, φ z⟫_ℝ ∂ν) + (∫ z, ⟪W n z, D n i φ z⟫_ℝ ∂ν) = 0) →
        ∃ δ : ℝ, 0 < δ ∧ Metric.ball x δ ⊆ U ∧
          ∃ F : ℕ → E4 → Quaternion ℝ, ∀ n,
            F n =ᵐ[volume.restrict (Metric.ball x δ)] W n ∧
            ContDiffOn ℝ 1 (F n) (Metric.ball x δ) ∧
            ∀ i z, z ∈ Metric.ball x δ →
              fderiv ℝ (F n) z (EuclideanSpace.single i (1 : ℝ)) =
                T' i n z - B i (σ n) z * F n z + F n z * C i (σ n) z := one_actual_off_axis_first_test_recovers_the_gauge_without_unit_comparison

end KnotHolonomy.ProofExecution20261113.OriginalOneActualOffAxisFirstTestRecoversTheGaugeWithoutUnitComparison
