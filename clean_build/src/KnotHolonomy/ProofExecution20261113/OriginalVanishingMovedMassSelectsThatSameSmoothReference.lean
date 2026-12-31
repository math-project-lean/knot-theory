import KnotHolonomy.ProofExecution20261113.OriginalOneSmallNativeGermGivesBothStrongReadsOfItsActualConnection

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts

local notation "E4" => Model 4
local notation "Quat" => Quaternion ℝ

namespace KnotHolonomy.ProofExecution20261113.OriginalVanishingMovedMassSelectsThatSameSmoothReference

/-- Use the domination before composing with the measurable map. This also
gives a measurable representative of the cost on the original window. -/
private theorem pull_cost
    {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (C : ℝ≥0∞)
    (W : Set E4) (π₀ : E4 → Y) (hπ : Measurable π₀)
    (hdom : Measure.map π₀ (volume.restrict W) ≤ C • μ)
    (X : Y → PiLp 2 (fun _ : Fin 4 => Quat)) (η : ℝ≥0∞)
    (hm : AEMeasurable (fun p => ‖X p‖) μ)
    (hcost : (∫⁻ p, ENNReal.ofReal (‖X p‖ ^ 2) ∂μ) ≤ η) :
    AEMeasurable (fun z => ENNReal.ofReal (‖X (π₀ z)‖ ^ 2)) (volume.restrict W) ∧
    (∫⁻ z in W, ENNReal.ofReal (‖X (π₀ z)‖ ^ 2)) ≤ C * η := by
  let f := fun p => ENNReal.ofReal (‖X p‖ ^ 2)
  have hf : AEMeasurable f μ := (hm.pow_const (2 : ℕ)).ennreal_ofReal
  have hfπ := hf.mono_ac (Measure.absolutelyContinuous_of_le_smul hdom)
  have hπ' : AEMeasurable π₀ (volume.restrict W) := hπ.aemeasurable
  refine ⟨hfπ.comp_aemeasurable' hπ', ?_⟩
  change (∫⁻ z in W, f (π₀ z)) ≤ C * η
  rw [← lintegral_map' hfπ hπ']
  calc
    _ ≤ ∫⁻ p, f p ∂(C • μ) := lintegral_mono' hdom (le_refl f)
    _ = C * ∫⁻ p, f p ∂μ := lintegral_smul_measure C f
    _ ≤ C * η := mul_le_mul_of_nonneg_left hcost bot_le

/-- The carrier need not be measurable. Only the lower bound on the cost
is transferred from points of the carrier to the whole restricted measure. -/
private theorem lower_on_carrier
    (D : Set E4) (f : E4 → ℝ≥0∞) (a : ℝ≥0∞)
    (hf : AEMeasurable f (volume.restrict D))
    (h : ∀ᵐ z ∂(volume : Measure E4), z ∈ D → a ≤ f z) :
    ∀ᵐ z ∂volume.restrict D, a ≤ f z := by
  have he := ae_imp_of_ae_restrict hf.ae_eq_mk
  have hm : MeasurableSet {z | a ≤ hf.mk f z} :=
    measurableSet_le measurable_const hf.measurable_mk
  have hmk : ∀ᵐ z ∂volume.restrict D, a ≤ hf.mk f z := by
    apply (ae_restrict_iff hm).2
    filter_upwards [h, he] with z hz hez hD
    rw [← hez hD]
    exact hz hD
  filter_upwards [hmk, hf.ae_eq_mk] with z hz hez
  rw [hez]
  exact hz

/-- A test ball in the open chart has its full volume even when we
restrict to the possibly nonmeasurable carrier first. -/
private theorem cost_of_ball
    (U W D : Set E4) (hW : volume.restrict W = volume.restrict U)
    (hD : MeasurableSet D) (hsub : D ⊆ U)
    (f : E4 → ℝ≥0∞) (hf : AEMeasurable f (volume.restrict W))
    (a : ℝ≥0∞)
    (hl : ∀ᵐ z ∂(volume : Measure E4), z ∈ D ∩ W → a ≤ f z) :
    a * volume D ≤ ∫⁻ z in W, f z := by
  have he : volume.restrict (D ∩ W) = volume.restrict D := by
    rw [← Measure.restrict_restrict hD, hW, Measure.restrict_restrict hD,
      inter_eq_left.mpr hsub]
  have hle : volume.restrict (D ∩ W) ≤ volume.restrict W :=
    Measure.restrict_mono_set volume inter_subset_right
  have ha := lower_on_carrier (D ∩ W) f a (hf.mono_measure hle) hl
  calc
    a * volume D = ∫⁻ _ in D, a := (setLIntegral_const D a).symm
    _ = ∫⁻ _ in D ∩ W, a := by rw [he]
    _ ≤ ∫⁻ z in D ∩ W, f z := lintegral_mono_ae ha
    _ ≤ ∫⁻ z in W, f z := lintegral_mono' hle (le_refl f)

/-- Only the column bound is needed. The frame may depend on the point
without any regularity hypothesis. -/
private theorem column_norm_bound
    (L : Quat ≃ₗᵢ[ℝ] Quat) (m : Fin 4 → ℝ)
    (hm : ∑ k, (m k) ^ 2 ≤ (2 : ℝ) ^ 2)
    (v : PiLp 2 (fun _ : Fin 4 => Quat)) :
    ‖∑ k, m k • L (v k)‖ ≤ 8 * ‖v‖ := by
  have hentry (k : Fin 4) : ‖m k‖ ≤ 2 := by
    have hs : (m k) ^ 2 ≤ ∑ i, (m i) ^ 2 :=
      Finset.single_le_sum (f := fun i => (m i) ^ 2)
        (fun i _ => sq_nonneg (m i)) (Finset.mem_univ k)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith [hs.trans hm], by nlinarith [hs.trans hm]⟩
  have hterm (k : Fin 4) : ‖m k • L (v k)‖ ≤ 2 * ‖v‖ := by
    rw [norm_smul, L.norm_map]
    exact mul_le_mul (hentry k) (PiLp.norm_apply_le v k) (norm_nonneg _) (by norm_num)
  calc
    _ ≤ ∑ k, ‖m k • L (v k)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 4, 2 * ‖v‖ := Finset.sum_le_sum fun k _ => hterm k
    _ = 8 * ‖v‖ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

private theorem small_unscaled_error
    (V : Set E4) (A : ℕ → E4 → Quat) (B : E4 → Quat) (σ : ℕ → ℝ)
    (hσ : ∀ n, 1 ≤ σ n)
    (hu : TendstoUniformlyOn (fun n z => σ n • (A n z - B z))
      (fun _ => 0) atTop V)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ z ∈ V, ‖A n z - B z‖ < δ := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with n hn z hz
  have he := hn z hz
  rw [dist_zero_left, norm_smul, Real.norm_eq_abs] at he
  exact lt_of_le_of_lt
    (le_mul_of_one_le_left (norm_nonneg _) ((hσ n).trans (le_abs_self _))) he

/-- A strict gap at one point forces a common lower bound throughout
one ball for the error in the second reference. -/
private theorem gap_ball
    (V : Set E4) (hV : IsOpen V)
    (B Bc : E4 → Quat) (hb : ContinuousOn B V) (hc : ContinuousOn Bc V)
    (z : E4) (hz : z ∈ V) (hne : B z ≠ Bc z) :
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ Metric.ball z r ⊆ V ∧
      ∀ y ∈ Metric.ball z r, 2 * δ < ‖B y - Bc y‖ := by
  let δ := ‖B z - Bc z‖ / 3
  have hp : 0 < ‖B z - Bc z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hδ : 0 < δ := div_pos hp (by norm_num)
  have hlt : 2 * δ < ‖B z - Bc z‖ := by
    unfold δ
    linarith
  have hcont : ContinuousAt (fun y => ‖B y - Bc y‖) z :=
    (hb.sub hc).norm.continuousAt (hV.mem_nhds hz)
  have hnear : {y | 2 * δ < ‖B y - Bc y‖} ∈ 𝓝 z :=
    hcont (Ioi_mem_nhds hlt)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hV.mem_nhds hz) hnear)
  exact ⟨δ, r, hδ, hr, fun _ hy => (hball hy).1, fun _ hy => (hball hy).2⟩

private theorem cost_gap
    (a b c : Quat) (v : PiLp 2 (fun _ : Fin 4 => Quat))
    (δ : ℝ) (hδ : 0 < δ)
    (hlarge : 2 * δ < ‖b - c‖)
    (hclose : ‖a - b‖ < δ)
    (hrow : ‖a - c‖ ≤ 8 * ‖v‖) :
    ENNReal.ofReal ((δ / 8) ^ 2) ≤ ENNReal.ofReal (‖v‖ ^ 2) := by
  have htri : ‖b - c‖ ≤ ‖a - b‖ + ‖a - c‖ := by
    rw [norm_sub_rev a b]
    simpa only [dist_eq_norm] using dist_triangle b a c
  have hlow : δ / 8 ≤ ‖v‖ := by linarith
  exact ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (by positivity) hlow 2)

/-- No regularity of the approximants is required. A single index
simultaneously satisfies the uniform estimate and the integral test. -/
private theorem identify_reference
    (U W V : Set E4) (hV : IsOpen V) (hsub : V ⊆ U)
    (hW : volume.restrict W = volume.restrict U)
    (v : ℕ → E4 → PiLp 2 (fun _ : Fin 4 => Quat))
    (η : ℕ → ℝ≥0∞) (hη : Tendsto η atTop (𝓝 0))
    (hm : ∀ n, AEMeasurable (fun z => ENNReal.ofReal (‖v n z‖ ^ 2))
      (volume.restrict W))
    (hcost : ∀ n, (∫⁻ z in W, ENNReal.ofReal (‖v n z‖ ^ 2)) ≤ η n)
    (A : ℕ → E4 → Quat) (B Bc : E4 → Quat) (σ : ℕ → ℝ)
    (hσ : ∀ n, 1 ≤ σ n)
    (hb : ContinuousOn B V) (hc : ContinuousOn Bc V)
    (hrow : ∀ᵐ z ∂(volume : Measure E4), z ∈ W →
      ∀ n, ‖A n z - Bc z‖ ≤ 8 * ‖v n z‖)
    (hu : TendstoUniformlyOn (fun n z => σ n • (A n z - B z))
      (fun _ => 0) atTop V) :
    EqOn B Bc V := by
  intro z hz
  by_contra hne
  obtain ⟨δ, r, hδ, hr, hball, hgap⟩ := gap_ball V hV B Bc hb hc z hz hne
  let D := Metric.ball z r
  let a := ENNReal.ofReal ((δ / 8) ^ 2)
  have hvol : 0 < volume D :=
    Measure.measure_pos_of_mem_nhds volume (Metric.ball_mem_nhds z hr)
  have ha : 0 < a := ENNReal.ofReal_pos.mpr (by positivity)
  have hp : 0 < a * volume D := ENNReal.mul_pos_iff.mpr ⟨ha, hvol⟩
  have hsmall : ∀ᶠ n in atTop, η n < a * volume D :=
    hη.eventually (gt_mem_nhds hp)
  obtain ⟨n, hn, hclose⟩ :=
    (hsmall.and (small_unscaled_error V A B σ hσ hu δ hδ)).exists
  have hlow : a * volume D ≤ ∫⁻ y in W, ENNReal.ofReal (‖v n y‖ ^ 2) := by
    refine cost_of_ball U W D hW Metric.isOpen_ball.measurableSet
      (hball.trans hsub) _ (hm n) a ?_
    filter_upwards [hrow] with y hy hmem
    exact cost_gap (A n y) (B y) (Bc y) (v n y) δ hδ
      (hgap y hmem.1) (hclose y (hball hmem.1)) (hy hmem.2 n)
  exact (not_le.mpr hn) (hlow.trans (hcost n))

private theorem transport_reference
    (V : Set E4) (hV : V ∈ 𝓝 (0 : E4))
    (A : ℕ → E4 → Quat) (B Bc : E4 → Quat) (σ : ℕ → ℝ)
    (heq : EqOn B Bc V)
    (hs : StrongReadAt 3 0 (fun n z => σ n • (A n z - B z))) :
    StrongReadAt 3 0 (fun n z => σ n • (A n z - Bc z)) := by
  have h :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 0 (Metric.mem_ball_self one_pos)
  refine h.1 _ _ hs ?_
  filter_upwards [hV] with z hz n
  rw [heq hz]

theorem vanishing_moved_mass_selects_that_same_smooth_reference :
  ∀ {Y : Type} [MeasurableSpace Y] (μ : ℕ → Measure Y) (C : ℝ≥0∞), C ≠ ⊤ →
    ∀ (U W : Set E4), IsOpen U → 0 ∈ U → volume.restrict W = volume.restrict U →
    ∀ π₀ : ℕ → E4 → Y, (∀ n, Measurable (π₀ n)) →
      (∀ n, Measure.map (π₀ n) (volume.restrict W) ≤ C • μ n) →
    ∀ (X : ℕ → Y → PiLp 2 (fun _ : Fin 4 => Quat)) (η : ℕ → ℝ≥0∞),
      Tendsto η atTop (𝓝 0) →
      (∀ n, AEMeasurable (fun p => ‖X n p‖) (μ n)) →
      (∀ n, (∫⁻ p, ENNReal.ofReal (‖X n p‖ ^ 2) ∂μ n) ≤ η n) →
    ∀ (frame : E4 → Quat ≃ₗᵢ[ℝ] Quat) (M : E4 → Matrix (Fin 4) (Fin 4) ℝ),
      (∀ z ∈ W, ∀ j, ∑ k, (M z k j) ^ 2 ≤ (2 : ℝ) ^ 2) →
    ∀ (A : ℕ → Fin 4 → E4 → Quat) (B Bc : Fin 4 → E4 → Quat) (σ : ℕ → ℝ),
      (∀ n, 1 ≤ σ n) →
      (∀ j, ContinuousOn (B j) U ∧ ContinuousOn (Bc j) U) →
      (∀ᵐ z ∂volume.restrict W, ∀ n j, A n j z - Bc j z =
        ∑ k, M z k j • frame z (X n (π₀ n z) k)) →
      (∀ j, StrongReadAt 3 0 (fun n z => σ n • (A n j z - B j z))) →
      (∀ j, TendstoUniformlyOn (fun n z => σ n • (A n j z - B j z))
        (fun _ => 0) atTop (U ∩ Metric.ball 0 (1 / 4))) →
      (∀ j, EqOn (B j) (Bc j) (U ∩ Metric.ball 0 (1 / 4))) ∧
      (∀ j, StrongReadAt 3 0 (fun n z => σ n • (A n j z - Bc j z))) := by
  intro Y mY μ C hC U W hU h0 hW π₀ hπ hdom X η hη hm hmass
    frame M hM A B Bc σ hσ hcont hdiff hs hu
  let V := U ∩ Metric.ball (0 : E4) (1 / 4)
  have hV : IsOpen V := hU.inter Metric.isOpen_ball
  have hsub : V ⊆ U := inter_subset_left
  have hz : (0 : E4) ∈ V := ⟨h0, Metric.mem_ball_self (by norm_num)⟩
  let v := fun n z => X n (π₀ n z)
  have hlim : Tendsto (fun n => C * η n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hη (Or.inr hC)
  have hpull (n : ℕ) :=
    pull_cost (μ n) C W (π₀ n) (hπ n) (hdom n) (X n) (η n) (hm n) (hmass n)
  have heq : ∀ j, EqOn (B j) (Bc j) V := by
    intro j
    refine identify_reference U W V hV hsub hW v (fun n => C * η n) hlim
      (fun n => (hpull n).1) (fun n => (hpull n).2) (fun n => A n j)
      (B j) (Bc j) σ hσ ((hcont j).1.mono hsub) ((hcont j).2.mono hsub) ?_ (hu j)
    filter_upwards [ae_imp_of_ae_restrict hdiff] with z he hw n
    rw [he hw n j]
    exact column_norm_bound (frame z) (fun k => M z k j) (hM z hw j) (v n z)
  exact ⟨heq, fun j => transport_reference V (hV.mem_nhds hz)
    (fun n => A n j) (B j) (Bc j) σ (heq j) (hs j)⟩

private theorem checkedExpected :
  ∀ {Y : Type} [MeasurableSpace Y] (μ : ℕ → Measure Y) (C : ℝ≥0∞), C ≠ ⊤ →
    ∀ (U W : Set E4), IsOpen U → 0 ∈ U → volume.restrict W = volume.restrict U →
    ∀ π₀ : ℕ → E4 → Y, (∀ n, Measurable (π₀ n)) →
      (∀ n, Measure.map (π₀ n) (volume.restrict W) ≤ C • μ n) →
    ∀ (X : ℕ → Y → PiLp 2 (fun _ : Fin 4 => Quat)) (η : ℕ → ℝ≥0∞),
      Tendsto η atTop (𝓝 0) →
      (∀ n, AEMeasurable (fun p => ‖X n p‖) (μ n)) →
      (∀ n, (∫⁻ p, ENNReal.ofReal (‖X n p‖ ^ 2) ∂μ n) ≤ η n) →
    ∀ (frame : E4 → Quat ≃ₗᵢ[ℝ] Quat) (M : E4 → Matrix (Fin 4) (Fin 4) ℝ),
      (∀ z ∈ W, ∀ j, ∑ k, (M z k j) ^ 2 ≤ (2 : ℝ) ^ 2) →
    ∀ (A : ℕ → Fin 4 → E4 → Quat) (B Bc : Fin 4 → E4 → Quat) (σ : ℕ → ℝ),
      (∀ n, 1 ≤ σ n) →
      (∀ j, ContinuousOn (B j) U ∧ ContinuousOn (Bc j) U) →
      (∀ᵐ z ∂volume.restrict W, ∀ n j, A n j z - Bc j z =
        ∑ k, M z k j • frame z (X n (π₀ n z) k)) →
      (∀ j, StrongReadAt 3 0 (fun n z => σ n • (A n j z - B j z))) →
      (∀ j, TendstoUniformlyOn (fun n z => σ n • (A n j z - B j z))
        (fun _ => 0) atTop (U ∩ Metric.ball 0 (1 / 4))) →
      (∀ j, EqOn (B j) (Bc j) (U ∩ Metric.ball 0 (1 / 4))) ∧
      (∀ j, StrongReadAt 3 0 (fun n z => σ n • (A n j z - Bc j z))) := vanishing_moved_mass_selects_that_same_smooth_reference

end KnotHolonomy.ProofExecution20261113.OriginalVanishingMovedMassSelectsThatSameSmoothReference
