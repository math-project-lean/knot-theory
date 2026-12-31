import KnotHolonomy.ProofExecution20261113.OriginalOneOffAxisTestRestrictsEveryWindowAndKeepsBothResidualScales
import KnotHolonomy.ProofExecution20261113.OriginalTheActualCurvatureSuppliesBothSignedTestsAfterTheSameRightGauge
import KnotHolonomy.ProofExecution20261113.OriginalOnlyTheFirstWeakRowsSupplyOneUniformInteriorCurvatureApproximation
import KnotHolonomy.ProofExecution20261113.OriginalTheFirstWeakRowsAloneGiveThePhysicalRightGaugeThirdJetEstimate
import KnotHolonomy.ProofExecution20261113.OriginalTwoPhysicalScalesGiveOneActualNormalizedGaugeThroughTheAxis
import KnotHolonomy.ProofExecution20261113.OriginalOneSubsequenceGivesTheStrongGaugeAndFourContinuousResidualReadings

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
open OriginalOneOffAxisTestRestrictsEveryWindowAndKeepsBothResidualScales
open OriginalTheActualCurvatureSuppliesBothSignedTestsAfterTheSameRightGauge
open OriginalOnlyTheFirstWeakRowsSupplyOneUniformInteriorCurvatureApproximation
open OriginalTheFirstWeakRowsAloneGiveThePhysicalRightGaugeThirdJetEstimate
open OriginalOneSubsequenceGivesTheStrongGaugeAndFourContinuousResidualReadings

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundedPhysicalRowsSelectOneStrongGaugeWithoutASmallnessHypothesis

open private fixedStrongRows from
  KnotHolonomy.ProofExecution20261113.OriginalTwoPhysicalScalesGiveOneActualNormalizedGaugeThroughTheAxis

-- The normal coordinate is a nonzero real-linear map. Deleting its kernel
-- leaves exactly the measure used to read the unpunctured residual rows.
private theorem puncturedMeasure
    (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
    (O : Set E4) (hO : IsOpen O) :
    let Z := {x : E4 | (WithLp.ofLp (split x)).2 = 0}
    IsOpen (O \ Z) ∧ volume.restrict (O \ Z) = volume.restrict O := by
  intro Z
  have hn : Continuous (fun x : E4 => (WithLp.ofLp (split x)).2) :=
    ((WithLp.prod_continuous_ofLp 2 (EuclideanSpace ℝ (Fin 2)) ℂ).comp
      split.continuous).snd
  have hZ : IsClosed Z := isClosed_eq hn continuous_const
  let S : Submodule ℝ E4 :=
    { carrier := Z
      zero_mem' := by
        change (WithLp.ofLp (split 0)).2 = 0
        rw [map_zero, WithLp.ofLp_zero, Prod.snd_zero]
      add_mem' := by
        intro x y hx hy
        change (WithLp.ofLp (split x)).2 = 0 at hx
        change (WithLp.ofLp (split y)).2 = 0 at hy
        change (WithLp.ofLp (split (x + y))).2 = 0
        rw [map_add, WithLp.ofLp_add, Prod.snd_add, hx, hy, add_zero]
      smul_mem' := by
        intro a x hx
        change (WithLp.ofLp (split x)).2 = 0 at hx
        change (WithLp.ofLp (split (a • x))).2 = 0
        rw [map_smul, WithLp.ofLp_smul, Prod.smul_snd, hx, smul_zero] }
  have hproper : S ≠ ⊤ := by
    intro h
    have hx : split.symm (WithLp.toLp 2 (0, 1)) ∈ S := by
      rw [h]
      exact Submodule.mem_top
    change (WithLp.ofLp (split (split.symm (WithLp.toLp 2 (0, 1))))).2 = 0 at hx
    rw [split.apply_symm_apply] at hx
    exact one_ne_zero (show (1 : ℂ) = 0 from hx)
  have hnull : volume Z = 0 := Measure.addHaar_submodule volume S hproper
  exact ⟨hO.sdiff hZ, Measure.restrict_congr_set (sdiff_null_ae_eq_self hnull)⟩

-- All four columns of the approximating connection use the same index.
private theorem interiorColumns
    (V : Set E4) (hV : IsOpen V) (hVB : V ⊆ Ball)
    (A : Fin 4 → E4 → Quaternion ℝ)
    (a : Fin 4 → Fin 4 → E4 → Quaternion ℝ)
    (hA : ∀ j, ContinuousOn (A j) V)
    (hrows : ∀ O : Set E4, IsOpen O → IsCompact (closure O) → closure O ⊆ V →
      ∀ i j, MemLp (a i j) 2 (volume.restrict O) ∧ weakSixLocalDirection O (A j) (a i j) i) :
    let d := fun (i : Fin 4) (v : E4 → Quaternion ℝ) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
    ∀ L : Set E4, IsCompact L → L ⊆ V →
    ∃ An : ℕ → Fin 4 → E4 → Quaternion ℝ,
      (∀ m j, ContDiff ℝ ∞ (An m j)) ∧
      (∀ j, TendstoUniformlyOn (fun m => An m j) (A j) atTop L) ∧
      ∀ i j,
        (∀ m, MemLp (fun x => d i (An m j) x - a i j x) 2 (volume.restrict L)) ∧
        Tendsto (fun m => eLpNorm (fun x => d i (An m j) x - a i j x) 2
          (volume.restrict L)) atTop (𝓝 0) := by
  intro d L hL hLV
  have hcol (j : Fin 4) :=
    only_the_first_weak_rows_supply_one_uniform_interior_curvature_approximation
      (Quaternion ℝ) V hV hVB (A j) (fun i => a i j) (hA j)
      (fun O hO hc hsub i => hrows O hO hc hsub i j) L hL hLV
  let F := fun j => Classical.choose (hcol j)
  have hF (j : Fin 4) := Classical.choose_spec (hcol j)
  exact ⟨fun m j => F j m, fun m j => ((hF j).1 m).1,
    fun j => (hF j).2.1, fun i j => (hF j).2.2 i⟩

-- The support and all three derivative orders stay attached to one choice
-- of physical coordinates. Only the estimate is enlarged, uniformly in n.
private theorem uniformCutJets
    (K : Set E4) (θ : E4 → ℝ) (x₀ : E4) (r : ℝ)
    (hone : EqOn θ 1 (Metric.closedBall x₀ r))
    (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (coord : (Fin 2 × Fin 2) ≃ Fin 4)
    (R : Fin 4 → ℕ → E4 → Quaternion ℝ)
    (c : ℕ → ℝ) (A₀ : ℝ) (hbound : ∀ n, c n ≤ A₀)
    (h : ∀ n, ∃ v : Fin 4 → E4 → C4,
    (∀ l x i, v l x i = (⟪b l, R (coord i) n x⟫_ℝ : ℂ)) ∧
    let w₂ := fun (l : Fin 4) (x : E4) => θ x • v l x
    (∀ l, Function.support (w₂ l) ⊆ K ∧ MemLp (w₂ l) 2 volume ∧
      (eLpNorm (w₂ l) 2 volume).toReal ≤ c n) ∧
    ∃ (U₁ : Fin 4 → Fin 4 → E4 → C4) (D₂ : Fin 4 → Fin 4 → Fin 4 → E4 → C4)
    (Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4),
    (∀ l j, Function.support (U₁ l j) ⊆ K ∧ MemLp (U₁ l j) 2 volume ∧
      firstWeakJet (w₂ l) (U₁ l j) j ∧ (eLpNorm (U₁ l j) 2 volume).toReal ≤ c n) ∧
    (∀ l j k, Function.support (D₂ l j k) ⊆ K ∧ MemLp (D₂ l j k) 2 volume ∧
      firstWeakJet (U₁ l j) (D₂ l j k) k ∧ (eLpNorm (D₂ l j k) 2 volume).toReal ≤ c n) ∧
    ∀ l j k i, Function.support (Q l j k i) ⊆ K ∧ MemLp (Q l j k i) 2 volume ∧
      firstWeakJet (D₂ l j k) (Q l j k i) i ∧
      (eLpNorm (Q l j k i) 2 volume).toReal ≤ c n) :
    let good := fun v : E4 → C4 =>
      Function.support v ⊆ K ∧ MemLp v 2 volume ∧ (eLpNorm v 2 volume).toReal ≤ A₀
    ∃ (w₂ : ℕ → Fin 4 → E4 → C4)
      (U₁ : ℕ → Fin 4 → Fin 4 → E4 → C4)
      (D₂ : ℕ → Fin 4 → Fin 4 → Fin 4 → E4 → C4)
      (Q : ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → E4 → C4),
      (∀ n l, good (w₂ n l)) ∧
      (∀ n l j, good (U₁ n l j) ∧ firstWeakJet (w₂ n l) (U₁ n l j) j) ∧
      (∀ n l j k, good (D₂ n l j k) ∧ firstWeakJet (U₁ n l j) (D₂ n l j k) k) ∧
      (∀ n l j k i, good (Q n l j k i) ∧ firstWeakJet (D₂ n l j k) (Q n l j k i) i) ∧
      ∀ n l, ∀ᵐ z ∂volume.restrict (Metric.ball x₀ r), ∀ i : Fin 4,
        ((w₂ n l z).ofLp (coord.symm i)).re = ⟪b l, R i n z⟫_ℝ := by
  intro good
  let v := fun n => Classical.choose (h n)
  have hv (n : ℕ) := Classical.choose_spec (h n)
  let w₂ := fun n l z => θ z • v n l z
  let U₁ := fun n => Classical.choose (hv n).2.2
  have hU (n : ℕ) := Classical.choose_spec (hv n).2.2
  let D₂ := fun n => Classical.choose (hU n)
  have hD (n : ℕ) := Classical.choose_spec (hU n)
  let Q := fun n => Classical.choose (hD n)
  have hQ (n : ℕ) := Classical.choose_spec (hD n)
  refine ⟨w₂, U₁, D₂, Q, ?_, ?_, ?_, ?_, ?_⟩
  · intro n l
    obtain ⟨hs, hm, he⟩ := (hv n).2.1 l
    exact ⟨hs, hm, he.trans (hbound n)⟩
  · intro n l j
    obtain ⟨hs, hm, hw, he⟩ := (hQ n).1 l j
    exact ⟨⟨hs, hm, he.trans (hbound n)⟩, hw⟩
  · intro n l j k
    obtain ⟨hs, hm, hw, he⟩ := (hQ n).2.1 l j k
    exact ⟨⟨hs, hm, he.trans (hbound n)⟩, hw⟩
  · intro n l j k i
    obtain ⟨hs, hm, hw, he⟩ := (hQ n).2.2 l j k i
    exact ⟨⟨hs, hm, he.trans (hbound n)⟩, hw⟩
  · intro n l
    have hO : IsOpen (Metric.ball x₀ r) := Metric.isOpen_ball
    filter_upwards [ae_restrict_mem (μ := volume) hO.measurableSet] with z hz
    intro i
    have hθ : θ z = 1 := hone (Metric.ball_subset_closedBall hz)
    have hi : v n l z (coord.symm i) = (⟪b l, R i n z⟫_ℝ : ℂ) := by
      simpa only [coord.apply_symm_apply] using (hv n).1 l z (coord.symm i)
    change ((θ z • v n l z).ofLp (coord.symm i)).re = _
    rw [hθ, one_smul]
    exact congrArg Complex.re hi

theorem bounded_physical_rows_select_one_strong_gauge_without_a_smallness_hypothesis :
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
    ∃ (σ : ℕ → ℕ) (δ : ℝ) (T : Fin 4 → ℕ → E4 → Quaternion ℝ)
      (F : ℕ → E4 → Quaternion ℝ),
      StrictMono σ ∧ 0 < δ ∧ Metric.ball x₀ δ ⊆ U ∧
      (∀ i, StrongReadAt 3 x₀ (T i)) ∧
      (∀ i n, Continuous (T i n) ∧
        T i n =ᵐ[volume.restrict (Metric.ball x₀ δ)] R i (σ n)) ∧
      ∀ n, F n =ᵐ[volume.restrict (Metric.ball x₀ δ)] (fun z => w (σ n) z * (Y (σ n) z)⁻¹) ∧
        ContDiffOn ℝ 1 (F n) (Metric.ball x₀ δ) ∧
        ∀ i z, z ∈ Metric.ball x₀ δ →
          d i (F n) z = T i n z - B i z * F n z + F n z * C i (σ n) z := by
  intro split normal Z U x₀ hU hx hUB R₀ hR₀ hbox ε hε G ρ B hG hpos hρ hB hG₀ hρ₀
    d D J hflat C b coord hC r' Y A a w R E₀ g₀ Phys hphys hρpos hCc hre M hM hbound
  have hrestrict := (one_off_axis_test_restricts_every_window_and_keeps_both_residual_scales
      split U x₀ hU hx hUB R₀ hR₀ hbox ε hε G ρ B hG hpos hρ hB hG₀ hρ₀
      hflat C b coord hC r' Y A a w hphys).1
  obtain ⟨s, hs, _, p, hp, hchart⟩ :=
    the_actual_curvature_supplies_both_signed_tests_after_the_same_right_gauge
      ε hε U hU x₀ hx G ρ B hG hpos hρ hB hG₀ hρ₀ hflat
  let G' := G ∘ p
  let ρ' := ρ ∘ p
  let B' := fun i => B i ∘ p
  let e := fun (q : Fin 6) (i j : Fin 4) =>
    if i = pairFirst q ∧ j = pairSecond q then (1 : ℝ) else 0
  let c := fun (k : Fin 3) (i j : Fin 4) (x : E4) =>
    -(ε * e (firstPairs k) i j +
      ∑ q : Fin 6, physicalHodgeCoefficient (G' x) (firstPairs k) q * e q i j)
  let g := fun (i j : Fin 4) (x : E4) => ρ' x * (G' x)⁻¹ j i
  obtain ⟨hB', _, _, hg, hc, hmove⟩ := hchart

  -- The larger window controls the cutoff jets. Its energy is bounded by
  -- the original energy, regardless of the position of the axis.
  let U' := U ∩ Metric.ball x₀ s
  have hU' : IsOpen U' := hU.inter Metric.isOpen_ball
  have hx' : x₀ ∈ U' := ⟨hx, Metric.mem_ball_self hs⟩
  have hU'B : U' ⊆ Ball := fun _ hy => hUB hy.1
  obtain ⟨W, _, _, hWU', r, hr, hrR, hsub,
      θ, _, _, hθone, _, K, hK, _, _, E, hE, solve⟩ :=
    the_first_weak_rows_alone_give_the_physical_right_gauge_third_jet_estimate
      split U' x₀ hU' hx' hU'B R₀ hR₀ hbox ε hε G ρ B
      (hG.mono inter_subset_left) (fun z hz => hpos z hz.1)
      (hρ.mono inter_subset_left) (fun i => (hB i).mono inter_subset_left)
      hG₀ hρ₀ (fun z hz => hflat z hz.1) C b coord hC
  have hWU : W ⊆ U := fun _ hz => (hWU' hz).1
  obtain ⟨hphysW, henergyW⟩ := hrestrict W hWU
  have hmax (n : ℕ) : E * E₀ W n ≤ E * M :=
    mul_le_mul_of_nonneg_left ((henergyW n).trans (hbound n)) hE
  have jets (n : ℕ) :=
    let hn := hphysW n
    let ht := hn.2.2.2
    let hw := ht.2.2.2
    solve n (r' n) (Y n) hn.1 hn.2.1 hn.2.2.1 (A n) (a n)
      ht.1 ht.2.1 ht.2.2.1 (w n) hw.1 hw.2.1 hw.2.2
  obtain ⟨w₂, U₁, D₂, Q, hw₂, hU₁, hD₂, hQ, hread⟩ :=
    uniformCutJets K θ x₀ r hθone b coord R (fun n => E * E₀ W n) (E * M) hmax jets
  obtain ⟨_, _, σ, hσ, recover⟩ :=
    one_subsequence_gives_the_strong_gauge_and_four_continuous_residual_readings
      split K (E * M) hK (mul_nonneg hE hM) w₂ U₁ D₂ Q hw₂ hU₁ hD₂ hQ coord

  let O := Metric.ball x₀ r
  let V := O \ Z
  have hr₂ : r < 2 * r := by linarith only [hr]
  have h₂₈ : 2 * r ≤ 8 * r := by linarith only [hr]
  have h₂W : Metric.closedBall x₀ (2 * r) ⊆ W :=
    (Metric.closedBall_subset_closedBall h₂₈).trans hsub
  have h₂B : Metric.closedBall x₀ (2 * r) ⊆ Ball := h₂W.trans (hWU.trans hUB)
  have hO₂ : O ⊆ Metric.closedBall x₀ (2 * r) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr₂.le)
  have hOW : O ⊆ W := hO₂.trans h₂W
  have hOU : O ⊆ U := hOW.trans hWU
  have hOs : O ⊆ Metric.ball x₀ s := fun _ hz => (hWU' (hOW hz)).2
  have hboxO : O ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi} :=
    hO₂.trans ((Metric.closedBall_subset_closedBall (h₂₈.trans hrR.le)).trans hbox)
  obtain ⟨hV, hmeasure⟩ := puncturedMeasure split O Metric.isOpen_ball
  have hVO : V ⊆ O := fun _ hz => hz.1
  have hVU := hVO.trans hOU
  have hVB := hVU.trans hUB
  have hpO (z : E4) (hz : z ∈ O) : p z = z := hp (hOs hz)
  have hGO : ContDiffOn ℝ ∞ G' O :=
    (hG.mono hOU).congr fun z hz => congrArg G (hpO z hz)
  have hρO : ContDiffOn ℝ ∞ ρ' O :=
    (hρ.mono hOU).congr fun z hz => congrArg ρ (hpO z hz)
  have hcenter : G' x₀ = 1 := (congrArg G (hp (Metric.mem_ball_self hs))).trans hG₀
  have hposO (z : E4) (hz : z ∈ O) : (G' z).PosDef := by
    change (G (p z)).PosDef
    rw [hpO z hz]
    exact hpos z (hOU hz)
  have hρposO (z : E4) (hz : z ∈ O) : 0 < ρ' z := by
    change 0 < ρ (p z)
    rw [hpO z hz]
    exact hρpos z (hOU hz)
  have hBO (i : Fin 4) (z : E4) (hz : z ∈ O) : B' i z = B i z :=
    congrArg (B i) (hpO z hz)
  have hreO (n : ℕ) (i : Fin 4) (z : E4) (hz : z ∈ O) :
      (B' i z).re = 0 ∧ (C i n z).re = 0 := by
    rw [hBO i z hz]
    exact hre n i z (hOU hz)
  have hfixed := fixedStrongRows U x₀ hU hx hUB B' (fun i => (hB' i).contDiffOn)

  -- Work on V itself. In particular the test need not extend smoothly
  -- across the axis, and both equations use the same right gauge Y n.
  have hphysO := (hrestrict O hOU).1
  let ν := volume.restrict V
  let W' := fun n z => w n z * (Y n z)⁻¹
  let D' := fun i n => D (fun j => C j n) B' i
  have moved (n : ℕ) :
      MemLp (W' n) 2 ν ∧ (∀ i, MemLp (R i n) 2 ν) ∧
      ∀ φ : E4 → Quaternion ℝ,
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
        (∀ i, (∫ z, ⟪R i n z, φ z⟫_ℝ ∂ν) + (∫ z, ⟪W' n z, D' i n φ z⟫_ℝ ∂ν) = 0) ∧
        ((∫ z, ∑ i, ∑ j, g i j z * ⟪R i n z, D' j n φ z⟫_ℝ ∂ν) = 0) ∧
        ∀ k : Fin 3,
          (∑ i, ∑ j, ((∫ z, ⟪R i n z, D' j n (fun y => c k i j y • φ y) z⟫_ℝ ∂ν) -
            ∫ z, ⟪R j n z, D' i n (fun y => c k i j y • φ y) z⟫_ℝ ∂ν) = 0) := by
    obtain ⟨hY, hunit, hmem, hrows, hJ, hA, hw, hweak, he⟩ := hphysO n
    have hAn := interiorColumns V hV hVB (A n) (a n) hA hrows
    have hmemV (i : Fin 4) : MemLp (r' n i) 2 ν :=
      (hmem i).mono_measure (Measure.restrict_mono hVO le_rfl)
    have htests := hmove V hV (hVO.trans hOs) (A n) (a n) hAn hJ hVB hA
      (w n) (r' n) hw hmemV hweak
    obtain ⟨hw', _, hR, _, hall⟩ :=
      htests (Y n) (fun i => C i n) (hY.mono hVO) (fun z hz => hunit z (hVO hz)) he
    exact ⟨hw', fun i => (hR i).1, hall⟩

  obtain ⟨d₀, _, hd₀r, T, hT, hstrong, δ, hδ, hδd, F, hF⟩ :=
    recover x₀ (2 * r) r hr hr₂ h₂B V hV hVO hmeasure R B' C
      (fun n => (moved n).2.1) (fun i => (hB' i).continuous.continuousOn)
      (fun n i => (hCc n i).mono hVU) hB' hC
      G' ρ' ε hε hcenter hGO hposO hρposO hρO hboxO hg hc
      (fun n φ hφ hk hsφ => ((moved n).2.2 φ hφ hk hsφ).2)
      b hread rfl hfixed hreO W' (fun n => (moved n).1)
      (fun n φ hφ hk hsφ => ((moved n).2.2 φ hφ hk hsφ).1)
  have hδO : Metric.ball x₀ δ ⊆ O := hδd.trans (Metric.ball_subset_ball hd₀r.le)
  refine ⟨σ, δ, T, F, hσ, hδ, hδO.trans hOU, hstrong, ?_, ?_⟩
  · intro i n
    exact ⟨(hT i n).1, (hT i n).2.filter_mono (ae_mono (Measure.restrict_mono hδd le_rfl))⟩
  · intro n
    refine ⟨(hF n).1, (hF n).2.1, ?_⟩
    intro i z hz
    rw [← hBO i z (hδO hz)]
    exact (hF n).2.2 i z hz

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
    ∃ (σ : ℕ → ℕ) (δ : ℝ) (T : Fin 4 → ℕ → E4 → Quaternion ℝ)
      (F : ℕ → E4 → Quaternion ℝ),
      StrictMono σ ∧ 0 < δ ∧ Metric.ball x₀ δ ⊆ U ∧
      (∀ i, StrongReadAt 3 x₀ (T i)) ∧
      (∀ i n, Continuous (T i n) ∧
        T i n =ᵐ[volume.restrict (Metric.ball x₀ δ)] R i (σ n)) ∧
      ∀ n, F n =ᵐ[volume.restrict (Metric.ball x₀ δ)] (fun z => w (σ n) z * (Y (σ n) z)⁻¹) ∧
        ContDiffOn ℝ 1 (F n) (Metric.ball x₀ δ) ∧
        ∀ i z, z ∈ Metric.ball x₀ δ →
          d i (F n) z = T i n z - B i z * F n z + F n z * C i (σ n) z := bounded_physical_rows_select_one_strong_gauge_without_a_smallness_hypothesis

end KnotHolonomy.ProofExecution20261113.OriginalBoundedPhysicalRowsSelectOneStrongGaugeWithoutASmallnessHypothesis
