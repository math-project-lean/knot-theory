import KnotHolonomy.ProofExecution20261113.OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows
import KnotHolonomy.ProofExecution20261113.OriginalStrongOrderedWeakColorJetsAssembledFromTheActualThreeFirstDerivativeRows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Function
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators Classical
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
set_option maxHeartbeats 580000000
set_option maxRecDepth 134000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows OriginalStrongOrderedWeakColorJetsAssembledFromTheActualThreeFirstDerivativeRows
set_option maxHeartbeats 698000000
set_option maxRecDepth 142000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheFourActualClassicalDerivativesRecoverOneMoreStrongOrderWithoutChangingSequences

private theorem cauchyOnBall (D : Set V) (hD : IsOpen D) (hm : volume D < ⊤)
    (f : ℕ → V → C) (ht : ∀ n, ContinuousOn (f n) D)
    (B : ℝ) (hb : ∀ n, ∀ z ∈ D, ‖f n z‖ ≤ B)
    (hc : ∀ z ∈ D, CauchySeq (fun n => f n z)) :
    let μ := (volume : Measure V).restrict D
    ∃ p : ℕ → Lp C 2 μ, CauchySeq p ∧ ∀ n, (fun z => p n z) =ᵐ[μ] f n := by
  intro μ
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hm.ne
  have hz : ∀ᵐ z ∂μ, z ∈ D := ae_restrict_mem hD.measurableSet
  have hmem (n : ℕ) : MemLp (f n) 2 μ := by
    apply MemLp.of_bound ((ht n).aestronglyMeasurable hD.measurableSet) B
    filter_upwards [hz] with z h using hb n z h
  let p : ℕ → Lp C 2 μ := fun n => (hmem n).toLp (f n)
  have he (n : ℕ) : (fun z => p n z) =ᵐ[μ] f n := (hmem n).coeFn_toLp
  refine ⟨p, ?_, he⟩
  let F : ℕ × ℕ → V → ℝ := fun m z => dist (f m.1 z) (f m.2 z) ^ 2
  have hmeas (m : ℕ × ℕ) : AEStronglyMeasurable (F m) μ := by
    simp only [F, dist_eq_norm]
    exact (((ht m.1).sub (ht m.2)).norm.pow 2).aestronglyMeasurable hD.measurableSet
  have hbound (m : ℕ × ℕ) : ∀ᵐ z ∂μ, ‖F m z‖ ≤ (B + B)^2 := by
    filter_upwards [hz] with z h
    change ‖dist (f m.1 z) (f m.2 z) ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ dist_nonneg ((dist_le_norm_add_norm _ _).trans
      (add_le_add (hb m.1 z h) (hb m.2 z h))) 2
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun m => F m z) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hz] with z h
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (cauchySeq_iff_tendsto_dist_atTop_0.mp (hc z h)).pow 2
  have hconv := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (F := F) (f := fun _ => (0 : ℝ)) (l := atTop)
    (fun _ => (B + B)^2) (Eventually.of_forall hmeas)
    (Eventually.of_forall hbound) (integrable_const _) hlim
  have hsq (m : ℕ × ℕ) : (∫ z, F m z ∂μ) = dist (p m.1) (p m.2) ^ 2 := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (p m.1) (p m.2), he m.1, he m.2] with z hs h1 h2
    change (p m.1 - p m.2) z = p m.1 z - p m.2 z at hs
    change p m.1 z = f m.1 z at h1
    change p m.2 z = f m.2 z at h2
    simp only [F, real_inner_self_eq_norm_sq, hs, h1, h2, dist_eq_norm]
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  simpa only [hsq, integral_zero, Real.sqrt_zero, Real.sqrt_sq dist_nonneg] using hconv.sqrt

private theorem testIdentity (O D : Set V) (hO : IsOpen O) (hDO : D ⊆ O)
    (f φ : V → C) (e : V) (hf : ContDiffOn ℝ 1 f O)
    (hp : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D) :
    (∫ z in D, inner ℝ (fderiv ℝ f z e) (φ z)) =
      -(∫ z in D, inner ℝ (f z) (fderiv ℝ φ z e)) := by
  have hsO := hs.trans hDO
  have ht : ContinuousOn (fun z => fderiv ℝ f z e) O :=
    (hf.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const
  have hp' : Continuous (fun z => fderiv ℝ φ z e) :=
    (hp.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint {r s : V → C} (hr : ContinuousOn r O) (hts : Continuous s)
      (hz : ∀ z ∉ tsupport φ, s z = 0) :
      Integrable (fun z => inner ℝ (r z) (s z)) (volume : Measure V) := by
    have hsub : support (fun z => inner ℝ (r z) (s z)) ⊆ tsupport φ := by
      intro z h
      by_contra h'
      exact h (by simp [hz z h'])
    exact (integrableOn_iff_integrable_of_support_subset hsub).mp
      (((hr.mono hsO).inner hts.continuousOn).integrableOn_compact hc)
  have hz : ∀ z ∉ tsupport φ, φ z = 0 := fun _ h => image_eq_zero_of_notMem_tsupport h
  have hz' : ∀ z ∉ tsupport φ, fderiv ℝ φ z e = 0 := fun z h => by
    rw [fderiv_of_notMem_tsupport ℝ h]; rfl
  have hparts := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := innerSL ℝ) (v := e) (f := f) (g := φ)
    (hint ht hp.continuous hz) (hint hf.continuousOn hp' hz')
    (hint hf.continuousOn hp.continuous hz)
    (fun z h => (hf.differentiableOn (by simp) z (hsO h)).differentiableAt (hO.mem_nhds (hsO h)))
    (fun z _ => hp.differentiable (by simp) z)
  change (∫ z, inner ℝ (f z) (fderiv ℝ φ z e)) =
    -(∫ z, inner ℝ (fderiv ℝ f z e) (φ z)) at hparts
  have hl : (∫ z in D, inner ℝ (fderiv ℝ f z e) (φ z)) =
      ∫ z, inner ℝ (fderiv ℝ f z e) (φ z) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z h => by
      rw [hz z (fun h' => h (hs h')), inner_zero_right]
  have hr : (∫ z in D, inner ℝ (f z) (fderiv ℝ φ z e)) =
      ∫ z, inner ℝ (f z) (fderiv ℝ φ z e) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z h => by
      rw [hz' z (fun h' => h (hs h')), inner_zero_right]
  rw [hl, hr, hparts, neg_neg]


theorem the_same_bounded_color_sequence_has_order_zero_and_gains_one_order_from_its_four_rows :
  ∀ (x : V) (f : ℕ → V → C) (O : Set V), IsOpen O → x ∈ O →
    x ∈ Metric.ball (0 : V) 1 →
    (∀ n, ContinuousOn (f n) O) →
    (∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ z ∈ O, ‖f n z‖ ≤ B) →
    (∀ z ∈ O, CauchySeq (fun n => f n z)) →
    StrongColorAt 0 x f ∧
    ∀ (k : ℕ) (d : Fin 4 → ℕ → V → C),
      (∀ n, ContDiffOn ℝ 1 (f n) O) →
      (∀ j, StrongColorAt k x (d j)) →
      (∀ᶠ z in 𝓝 x, ∀ n j, fderiv ℝ (f n) z (EuclideanSpace.single j (1 : ℝ)) = d j n z) →
      StrongColorAt (k+1) x f := by
  intro x f O hO hx hu ht hbounded hc
  obtain ⟨B, hB, hb⟩ := hbounded
  have base : StrongColorAt 0 x f := by
    obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (inter_mem (hO.mem_nhds hx) (Metric.isOpen_ball.mem_nhds hu))
    let D := Metric.ball x r
    have hDO : D ⊆ O := Metric.ball_subset_closedBall.trans (hs.trans inter_subset_left)
    have hm : volume D < ⊤ :=
      lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
        ((isCompact_closedBall x r).measure_lt_top)
    obtain ⟨p, hp, he⟩ := cauchyOnBall D Metric.isOpen_ball hm f
      (fun n => (ht n).mono hDO) B (fun n z h => hb n z (hDO h)) (fun z h => hc z (hDO h))
    refine ⟨r, hr, hs.trans inter_subset_right, fun n => (ht n).mono hDO,
      ⟨B, hB, fun n z h => hb n z (hDO h)⟩, fun z h => hc z (hDO h),
      fun n _ => p n, ?_, fun _ _ => hp⟩
    intro n
    refine ⟨?_, he n⟩
    intro l i h
    exact (Nat.not_lt_zero _ h).elim
  refine ⟨base, ?_⟩
  intro k d hf hd heq
  have alg := bounded_continuous_strong_color_germs_allow_restriction_finite_sums_and_smooth_bilinear_products k x hu
  have fsmall := (bounded_continuous_strong_color_germs_allow_restriction_finite_sums_and_smooth_bilinear_products
    0 x hu).1 f base
  let row : Fin 4 → Fin 3 → ℕ → V → C :=
    fun i q => if q = 0 then d i else fun _ _ => 0
  have hrow (i : Fin 4) (q : Fin 3) : StrongColorAt k x (row i q) := by
    unfold row
    split
    · exact hd i
    · exact alg.2.2.1 0
  have rowsmall := Filter.eventually_all.mpr fun i =>
    Filter.eventually_all.mpr fun q => alg.1 (row i q) (hrow i q)
  let E := {z : V | ∀ n j, fderiv ℝ (f n) z (EuclideanSpace.single j (1 : ℝ)) = d j n z}
  have hE : E ∈ 𝓝 x := heq
  obtain ⟨R, hR, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hO.mem_nhds hx) (inter_mem (Metric.isOpen_ball.mem_nhds hu) hE))
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have lt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < R := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)
  obtain ⟨r, hr, hrR, hfr, hrows⟩ := (pos.and (lt.and (fsmall.and rowsmall))).exists
  let D := Metric.ball x r
  let μ := (volume : Measure V).restrict D
  have hsub := (Metric.closedBall_subset_closedBall (x := x) hrR.le).trans hs
  have hDO : D ⊆ O := Metric.ball_subset_closedBall.trans (hsub.trans inter_subset_left)
  have hDE : D ⊆ E := Metric.ball_subset_closedBall.trans
    (fun _ h => (hsub h).2.2)
  obtain ⟨a, ha, ca⟩ := hfr 0 le_rfl
  choose z hz cz using fun i q => hrows i q k le_rfl
  let p : ℕ → Lp C 2 μ := fun n => a n []
  have hp : CauchySeq p := ca [] le_rfl
  obtain ⟨v, hv, cv⟩ :=
    all_actual_three_term_first_derivatives_assemble_one_more_strong_ordered_weak_color_jet
      D k p z hp (fun i q n => (hz i q n).1) cz (by
        intro i n φ hφ hcompact hsupport
        let e := EuclideanSpace.single i (1 : ℝ)
        have hmem : ∀ᵐ y ∂μ, y ∈ D := ae_restrict_mem Metric.isOpen_ball.measurableSet
        calc
          _ = ∫ y in D, inner ℝ (fderiv ℝ (f n) y e) (φ y) := by
            apply integral_congr_ae
            filter_upwards [hmem, (hz i 0 n).2, (hz i 1 n).2, (hz i 2 n).2] with y hy h0 h1 h2
            change z i 0 n [] y = d i n y at h0
            change z i 1 n [] y = 0 at h1
            change z i 2 n [] y = 0 at h2
            have hd' : fderiv ℝ (f n) y e = d i n y := hDE hy n i
            rw [h0, h1, h2, add_zero, add_zero, hd']
          _ = -(∫ y in D, inner ℝ (f n y) (fderiv ℝ φ y e)) :=
            testIdentity O D hO hDO (f n) φ e (hf n) hφ hcompact hsupport
          _ = _ := by
            apply congrArg Neg.neg
            apply integral_congr_ae
            filter_upwards [(ha n).2] with y hy
            change p n y = f n y at hy
            exact congrArg (fun b => inner ℝ b (fderiv ℝ φ y e)) hy.symm)
  refine ⟨r, hr, fun _ h => (hsub h).2.1,
    fun n => (ht n).mono hDO, ⟨B, hB, fun n y h => hb n y (hDO h)⟩,
    fun y h => hc y (hDO h), v, ?_, cv⟩
  intro n
  refine ⟨(hv n).1, ?_⟩
  rw [(hv n).2]
  exact (ha n).2

end KnotHolonomy.ProofExecution20261113.OriginalTheFourActualClassicalDerivativesRecoverOneMoreStrongOrderWithoutChangingSequences
