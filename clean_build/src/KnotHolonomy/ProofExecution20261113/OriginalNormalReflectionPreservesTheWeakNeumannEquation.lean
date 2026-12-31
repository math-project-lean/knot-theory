import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import KnotHolonomy.ProofExecution20261113.OriginalHalfSpaceReflectionPreservesActualDivCurlAndNeumannJets

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalReflectionPreservesTheWeakNeumannEquation


#eval IO.eprintln "B964:START:NOT_PASS"

private abbrev X := S4StereographicMetric.E4
private abbrev m : Measure X := volume
private abbrev b := S4StereographicMetric.basis
private abbrev n : Fin 4 := 3
private abbrev t (x : X) : ℝ := inner ℝ x (b n)
private abbrev R (x : X) : X := x - (2 * t x) • b n
private abbrev fold (x : X) : X := x - (t x - |t x|) • b n
private abbrev s (i : Fin 4) : ℝ := if i = n then -1 else 1
private abbrev d (f : X → ℝ) (i : Fin 4) (x : X) : ℝ := fderiv ℝ f x (b i)
private abbrev B (r : ℝ) : Set X := Metric.ball 0 r
private abbrev P (r : ℝ) : Set X := B r ∩ {x | 0 < t x}
private abbrev N (r : ℝ) : Set X := B r ∩ {x | t x < 0}
private abbrev μ (r : ℝ) : Measure X := m.restrict (B r)
private abbrev ν (r : ℝ) : Measure X := m.restrict (P r)
private abbrev νneg (r : ℝ) : Measure X := m.restrict (N r)

private def extend (e : ℝ) (f : X → ℝ) (x : X) : ℝ := by
  classical
  exact if 0 ≤ t x then f x else e * f (R x)

private theorem t_coord (x : X) : t x = x n := by
  simp only [t, b, S4StereographicMetric.basis, EuclideanSpace.inner_single_right,
    RCLike.conj_to_real, one_mul]

private abbrev coordCLM : X →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 4 => ℝ) n

private def reflectCLM : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X - (2 : ℝ) • coordCLM.smulRight (b n)

private theorem reflect_clm : R = reflectCLM := by
  funext x
  change x - (2 * t x) • b n = x - (2 : ℝ) • (x n • b n)
  rw [t_coord, smul_smul]

private theorem reflect_coord (x : X) (i : Fin 4) : R x i = s i * x i := by
  change x i - (2 * t x) * b n i = _
  rw [t_coord]
  by_cases hi : i = n
  · subst i
    simp [s, b, S4StereographicMetric.basis, EuclideanSpace.single]
    ring
  · simp [s, hi, b, S4StereographicMetric.basis, EuclideanSpace.single]

private theorem reflect_basis (i : Fin 4) : R (b i) = s i • b i := by
  ext k
  rw [reflect_coord]
  change s k * (b i k) = s i * (b i k)
  by_cases hk : i = k
  · subst k
    rfl
  · simp [b, S4StereographicMetric.basis, EuclideanSpace.single, Ne.symm hk]

private theorem reflect_norm (x : X) : ‖R x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [reflect_coord]
  by_cases hi : i = n <;> simp [s, hi]

private theorem reflect_values (x : X) : R (R x) = x ∧ t (R x) = -t x :=
  OriginalHalfSpaceReflectionPreservesActualDivCurlAndNeumannJets.the_original_half_space_reflection_preserves_its_normal_zero_weak_jets.2.1 x

private theorem reflect_preserves : MeasurePreserving R m m :=
  OriginalHalfSpaceReflectionPreservesActualDivCurlAndNeumannJets.the_original_half_space_reflection_preserves_its_normal_zero_weak_jets.1

private theorem plane_null : m {x | t x = 0} = 0 :=
  OriginalHalfSpaceReflectionPreservesActualDivCurlAndNeumannJets.the_original_half_space_reflection_preserves_its_normal_zero_weak_jets.2.2.1

private def reflectHomeo : X ≃ₜ X where
  toFun := R
  invFun := R
  left_inv := fun x => (reflect_values x).1
  right_inv := fun x => (reflect_values x).1
  continuous_toFun := by rw [reflect_clm]; exact reflectCLM.continuous
  continuous_invFun := by rw [reflect_clm]; exact reflectCLM.continuous

private theorem reflect_contDiff : ContDiff ℝ ∞ R := by
  rw [reflect_clm]
  exact reflectCLM.contDiff

private theorem t_continuous : Continuous t := continuous_id.inner continuous_const

private theorem measurable_P (r : ℝ) : MeasurableSet (P r) :=
  Metric.isOpen_ball.measurableSet.inter (measurableSet_lt measurable_const t_continuous.measurable)

private theorem measurable_N (r : ℝ) : MeasurableSet (N r) :=
  Metric.isOpen_ball.measurableSet.inter (measurableSet_lt t_continuous.measurable measurable_const)

private theorem pos_t {r : ℝ} {x : X} (hx : x ∈ P r) : 0 < t x := hx.2

private theorem neg_t {r : ℝ} {x : X} (hx : x ∈ N r) : t x < 0 := hx.2

private theorem reflect_half (r : ℝ) : MeasurePreserving R (νneg r) (ν r) := by
  have hPre : R ⁻¹' P r = N r := by
    ext x
    change (dist (R x) 0 < r ∧ 0 < t (R x)) ↔ (dist x 0 < r ∧ t x < 0)
    simp only [dist_zero_right, reflect_norm, (reflect_values x).2, neg_pos]
  change MeasurePreserving R (m.restrict (N r)) (ν r)
  rw [← hPre]
  exact reflect_preserves.restrict_preimage (measurable_P r)

private theorem measure_split (r : ℝ) : μ r = ν r + νneg r := by
  have hUnion : P r ∪ N r =ᵐ[m] B r := by
    have he : ∀ᵐ x ∂m, t x ≠ 0 := ae_iff.mpr (by simpa only [not_ne_iff] using plane_null)
    filter_upwards [he] with x hx
    apply propext
    change ((x ∈ B r ∧ 0 < t x) ∨ (x ∈ B r ∧ t x < 0)) ↔ x ∈ B r
    exact ⟨fun h => h.elim And.left And.left, fun h =>
      (lt_or_gt_of_ne hx).elim (fun ht => Or.inr ⟨h, ht⟩) (fun ht => Or.inl ⟨h, ht⟩)⟩
  have hDis : Disjoint (P r) (N r) := Set.disjoint_left.mpr fun _ hp hn =>
    lt_asymm (pos_t hp) (neg_t hn)
  exact (Measure.restrict_congr_set hUnion).symm.trans (Measure.restrict_union hDis (measurable_N r))

private theorem sign_parity (i : Fin 4) : s i = 1 ∨ s i = -1 := by
  by_cases hi : i = n <;> simp [s, hi]

private theorem reflected_norm_l2 (r e : ℝ) (he : e = 1 ∨ e = -1)
    (f : X → ℝ) (hf : MemLp f 2 (ν r)) :
    MemLp (extend e f) 2 (μ r) ∧
      eLpNorm (extend e f) 2 (μ r) = (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm f 2 (ν r) := by
  have haP : AEStronglyMeasurable (extend e f) (ν r) := hf.aestronglyMeasurable.congr <|
    (ae_restrict_mem (measurable_P r)).mono fun x hx => by simp [extend, (pos_t hx).le]
  have haN : AEStronglyMeasurable (extend e f) (νneg r) :=
    ((hf.aestronglyMeasurable.comp_measurePreserving (reflect_half r)).const_mul e).congr <|
      (ae_restrict_mem (measurable_N r)).mono fun x hx => by simp [extend, not_le.mpr (neg_t hx)]
  have hm : AEStronglyMeasurable (extend e f) (μ r) := by
    rw [measure_split]
    exact aestronglyMeasurable_add_measure_iff.mpr ⟨haP, haN⟩
  let I : ℝ≥0∞ := ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(ν r)
  have hDouble : (∫⁻ x, ‖extend e f x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(μ r)) = 2 * I := by
    rw [measure_split, lintegral_add_measure]
    have hP : (∫⁻ x, ‖extend e f x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(ν r)) = I := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurable_P r)] with x hx
      simp [extend, (pos_t hx).le]
    have hN : (∫⁻ x, ‖extend e f x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(νneg r)) = I := by
      calc
        _ = ∫⁻ x, ‖f (R x)‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(νneg r) := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem (measurable_N r)] with x hx
          rcases he with rfl | rfl <;> simp [extend, not_le.mpr (neg_t hx)]
        _ = _ := (reflect_half r).lintegral_comp_emb reflectHomeo.measurableEmbedding
          (fun x => ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal)
    rw [hP, hN, ← two_mul]
  have hFin : I < ⊤ :=
    lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by simp) hf.eLpNorm_lt_top
  have hLp : MemLp (extend e f) 2 (μ r) := by
    apply memLp_iff.mpr
    apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by simp) hm).mpr
    rw [hDouble]
    exact ENNReal.mul_lt_top (by norm_num) hFin
  refine ⟨hLp, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf.aestronglyMeasurable,
    hDouble]
  norm_num only [ENNReal.toReal_ofNat]
  exact ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)

#eval IO.eprintln "B964:EXACT_REFLECTION_NORM:NOT_PASS"

private theorem pair_reflection (r e : ℝ) (he : e = 1 ∨ e = -1) {a ψ : X → ℝ}
    (ha : MemLp a 2 (ν r)) (hψ : MemLp ψ 2 (μ r)) :
    (∫ x, extend e a x * ψ x ∂(μ r)) = ∫ x, a x * (ψ x + e * ψ (R x)) ∂(ν r) := by
  have hPair : Integrable (fun x => extend e a x * ψ x) (μ r) :=
    (reflected_norm_l2 r e he a ha).1.integrable_mul hψ
  have hPN : ν r ≤ μ r := Measure.restrict_mono inter_subset_left le_rfl
  have hNN : νneg r ≤ μ r := Measure.restrict_mono inter_subset_left le_rfl
  have hPos : Integrable (fun x => a x * ψ x) (ν r) :=
    ha.integrable_mul (hψ.mono_measure hPN)
  let right : X → ℝ := fun x => a x * (e * ψ (R x))
  have hAgree : (fun x => extend e a x * ψ x) =ᵐ[νneg r] right ∘ R := by
    filter_upwards [ae_restrict_mem (measurable_N r)] with x hx
    change extend e a x * ψ x = a (R x) * (e * ψ (R (R x)))
    rw [(reflect_values x).1]
    simp [extend, not_le.mpr (neg_t hx)]
    ring
  have hRight : Integrable right (ν r) :=
    ((reflect_half r).integrable_comp_emb reflectHomeo.measurableEmbedding).mp
      ((hPair.mono_measure hNN).congr hAgree)
  calc
    _ = (∫ x, extend e a x * ψ x ∂(ν r)) +
        (∫ x, extend e a x * ψ x ∂(νneg r)) := by
      rw [measure_split r, integral_add_measure (hPair.mono_measure hPN) (hPair.mono_measure hNN)]
    _ = (∫ x, a x * ψ x ∂(ν r)) + (∫ x, right x ∂(ν r)) := by
      congr 1
      · apply integral_congr_ae
        filter_upwards [ae_restrict_mem (measurable_P r)] with x hx
        simp [extend, (pos_t hx).le]
      · calc
          _ = ∫ x, (right ∘ R) x ∂(νneg r) := integral_congr_ae hAgree
          _ = _ := (reflect_half r).integral_comp reflectHomeo.measurableEmbedding right
    _ = _ := by
      rw [← integral_add hPos hRight]
      exact integral_congr_ae (Eventually.of_forall fun x => (mul_add _ _ _).symm)

private theorem pair_bound {ξ : Measure X} {a ψ : X → ℝ}
    (ha : MemLp a 2 ξ) (hψ : MemLp ψ 2 ξ) :
    ‖∫ x, a x * ψ x ∂ξ‖ ≤ (eLpNorm a 2 ξ).toReal * (eLpNorm ψ 2 ξ).toReal := by
  have hRead : inner ℝ (ha.toLp a) (hψ.toLp ψ) = (∫ x, a x * ψ x ∂ξ) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp, hψ.coeFn_toLp] with x hx hy
    change hψ.toLp ψ x * ha.toLp a x = a x * ψ x
    rw [hx, hy, mul_comm]
  rw [← hRead, ← Lp.norm_toLp a ha, ← Lp.norm_toLp ψ hψ]
  exact norm_inner_le_norm _ _

private theorem pair_limit {ξ : Measure X} {a ψ : X → ℝ} {u : ℕ → X → ℝ}
    (ha : MemLp a 2 ξ) (hψ : MemLp ψ 2 ξ)
    (hLim : Tendsto (fun k => eLpNorm (fun x => u k x - a x) 2 ξ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, u k x * ψ x ∂ξ) atTop (𝓝 (∫ x, a x * ψ x ∂ξ)) := by
  have hR := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hLim
  have hZero : Tendsto (fun k => (eLpNorm (fun x => u k x - a x) 2 ξ).toReal *
      (eLpNorm ψ 2 ξ).toReal) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero, zero_mul, Function.comp_apply] using
      hR.mul (tendsto_const_nhds (x := (eLpNorm ψ 2 ξ).toReal))
  have hFin : ∀ᶠ k in atTop, eLpNorm (fun x => u k x - a x) 2 ξ < ⊤ :=
    hLim.eventually (Iio_mem_nhds ENNReal.zero_lt_top)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hZero
  filter_upwards [hFin] with k hk
  have hErr : MemLp (fun x => u k x - a x) 2 ξ := memLp_iff.mpr hk
  have hu : MemLp (u k) 2 ξ := by
    have h : MemLp ((fun x => u k x - a x) + a) 2 ξ := hErr.add ha
    exact MemLp.ae_eq (Eventually.of_forall fun x => by
      change u k x - a x + a x = u k x
      ring) h
  have hEq : (∫ x, (u k x - a x) * ψ x ∂ξ) =
      (∫ x, u k x * ψ x ∂ξ) - ∫ x, a x * ψ x ∂ξ := by
    calc
      _ = ∫ x, u k x * ψ x - a x * ψ x ∂ξ :=
        integral_congr_ae (Eventually.of_forall fun _ => sub_mul _ _ _)
      _ = _ := integral_sub (hu.integrable_mul hψ) (ha.integrable_mul hψ)
  change ‖(∫ x, u k x * ψ x ∂ξ) - (∫ x, a x * ψ x ∂ξ)‖ ≤ _
  rw [← hEq]
  exact pair_bound hErr hψ

private theorem d_cont {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin 4) :
    Continuous (d φ i) := by
  have h1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  exact (h1.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem d_reflect {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin 4) (x : X) :
    d (φ ∘ R) i x = s i * d φ i (R x) := by
  have hD := ((hφ.differentiable (by simp) (R x)).hasFDerivAt.comp x
    (show HasFDerivAt R reflectCLM x by rw [reflect_clm]; exact reflectCLM.hasFDerivAt)).fderiv
  have hk := congrArg (fun L : X →L[ℝ] ℝ => L (b i)) hD
  change d (φ ∘ R) i x = fderiv ℝ φ (R x) (reflectCLM (b i)) at hk
  rw [hk, ← reflect_clm, reflect_basis, map_smul]
  rfl

#eval IO.eprintln "B964:PAIRING_AND_COORDINATE_CHAIN_RULE:NOT_PASS"

private theorem test_cutoff {r : ℝ} (hr : 0 < r) {φ : X → ℝ}
    (hC : HasCompactSupport φ) (hS : tsupport φ ⊆ B r) :
    ∃ c : ContDiffBump (0 : X), c.rOut < r ∧ tsupport φ ⊆ B c.rIn := by
  have hSmall : ∃ a : ℝ, 0 < a ∧ a < r ∧ tsupport φ ⊆ B a := by
    by_cases h : (tsupport φ).Nonempty
    · obtain ⟨x, hx, hMax⟩ := hC.isCompact.exists_isMaxOn h continuous_norm.continuousOn
      have hXR : ‖x‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hS hx
      refine ⟨(‖x‖ + r) / 2, by positivity, by linarith, ?_⟩
      intro y hy
      have hyx : ‖y‖ ≤ ‖x‖ := hMax hy
      change dist y 0 < (‖x‖ + r) / 2
      rw [dist_zero_right]
      linarith
    · refine ⟨r / 2, by positivity, by linarith, ?_⟩
      intro x hx
      exact False.elim (h ⟨x, hx⟩)
  obtain ⟨a, ha0, ha, hA⟩ := hSmall
  refine ⟨⟨a, (a + r) / 2, ha0, by linarith⟩, ?_, hA⟩
  change (a + r) / 2 < r
  linarith

private theorem restrict_test_pair {r : ℝ} (a ψ : X → ℝ) (hS : tsupport ψ ⊆ B r) :
    (∫ x, a x * ψ x ∂(μ r)) = ∫ x, a x * ψ x ∂m :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hS h)), mul_zero]

private theorem local_approx_identity {r : ℝ} (hr : 0 < r) {a φ : X → ℝ}
    (ha : ContDiffOn ℝ ∞ a (B r)) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ)
    (hφB : tsupport φ ⊆ B r) (i : Fin 4) :
    (∫ x, d a i x * (φ x + s i * φ (R x)) ∂(ν r)) =
      -(∫ x, a x * (d φ i x + d φ i (R x)) ∂(ν r)) := by
  obtain ⟨c, hcB, hcφ⟩ := test_cutoff hr hφC hφB
  let w : X → ℝ := fun x => c x * a x
  have hwC : HasCompactSupport w := c.hasCompactSupport.mul_right
  have hwB : tsupport w ⊆ B r :=
    tsupport_mul_subset_left.trans (c.tsupport_eq ▸ Metric.closedBall_subset_ball hcB)
  have hw : ContDiff ℝ ∞ w := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ B r
    · have hCut : ContDiff ℝ ∞ (c : X → ℝ) := c.contDiff
      exact hCut.contDiffAt.mul ((ha x hx).contDiffAt (Metric.isOpen_ball.mem_nhds hx))
    · have hOut : x ∉ tsupport w := fun hin => hx (hwB hin)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      exact notMem_tsupport_iff_eventuallyEq.mp hOut
  have hLoc (x : X) (hx : x ∈ B c.rIn) : w =ᶠ[𝓝 x] a := by
    filter_upwards [c.eventuallyEq_one_of_mem_ball hx] with y hy
    change c y = 1 at hy
    change c y * a y = a y
    rw [hy, one_mul]
  have hSuppD : tsupport (d φ i) ⊆ tsupport φ := tsupport_fderiv_apply_subset ℝ (b i)
  have hφZ {x : X} (hx : x ∉ B c.rIn) : φ x = 0 ∧ d φ i x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport (fun ht => hx (hcφ ht)),
      image_eq_zero_of_notMem_tsupport (fun ht => hx (hcφ (hSuppD ht)))⟩
  have hRZ {x : X} (hx : x ∉ B c.rIn) : φ (R x) = 0 ∧ d φ i (R x) = 0 :=
    hφZ (by simpa only [Metric.mem_ball, dist_zero_right, reflect_norm] using hx)
  have hAL (x : X) : d w i x * (φ x + s i * φ (R x)) = d a i x * (φ x + s i * φ (R x)) := by
    by_cases hx : x ∈ B c.rIn
    · have hd : d w i x = d a i x := congrArg (fun L : X →L[ℝ] ℝ => L (b i))
        ((hLoc x hx).fderiv_eq (𝕜 := ℝ))
      rw [hd]
    · simp [(hφZ hx).1, (hRZ hx).1]
  have hAR (x : X) : w x * (d φ i x + d φ i (R x)) = a x * (d φ i x + d φ i (R x)) := by
    by_cases hx : x ∈ B c.rIn
    · rw [(hLoc x hx).eq_of_nhds]
    · simp [(hφZ hx).2, (hRZ hx).2]
  have hCutJet :=
    (OriginalHalfSpaceReflectionPreservesActualDivCurlAndNeumannJets.the_original_half_space_reflection_preserves_its_normal_zero_weak_jets.2.2.2.2.1
      1 (Or.inl rfl) w (hw.of_le (by simp)) hwC (fun _ _ => one_mul _)).2 i φ hφ hφC
  have hGlobal : (∫ x, extend (s i) (d w i) x * φ x ∂m) =
      -(∫ x, extend 1 w x * d φ i x ∂m) := by
    simpa only [extend, one_mul, mem_ofPred_eq] using hCutJet.2.2
  have hφLp : MemLp φ 2 (μ r) := hφ.continuous.memLp_of_hasCompactSupport hφC
  have hDerLp : MemLp (d φ i) 2 (μ r) :=
    (d_cont hφ i).memLp_of_hasCompactSupport (hφC.fderiv_apply ℝ (b i))
  have hwLp : MemLp w 2 (ν r) := hw.continuous.memLp_of_hasCompactSupport hwC
  have hdwLp : MemLp (d w i) 2 (ν r) :=
    (d_cont hw i).memLp_of_hasCompactSupport (hwC.fderiv_apply ℝ (b i))
  rw [← restrict_test_pair (extend (s i) (d w i)) φ hφB,
    ← restrict_test_pair (extend 1 w) (d φ i) (hSuppD.trans hφB),
    pair_reflection r (s i) (sign_parity i) hdwLp hφLp,
    pair_reflection r 1 (Or.inl rfl) hwLp hDerLp] at hGlobal
  simp only [one_mul] at hGlobal
  exact (integral_congr_ae (Eventually.of_forall hAL)).symm.trans
    (hGlobal.trans (congrArg Neg.neg (integral_congr_ae (Eventually.of_forall hAR))))

private theorem reflected_first_jet {r : ℝ} (hr : 0 < r) {u g φ : X → ℝ} (i : Fin 4)
    (hu : MemLp u 2 (ν r)) (hg : MemLp g 2 (ν r))
    (a : ℕ → X → ℝ) (ha : ∀ k, ContDiffOn ℝ ∞ (a k) (B r))
    (huLim : Tendsto (fun k => eLpNorm (fun x => a k x - u x) 2 (ν r)) atTop (𝓝 0))
    (hgLim : Tendsto (fun k => eLpNorm (fun x => d (a k) i x - g x) 2 (ν r)) atTop (𝓝 0))
    (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) (hφB : tsupport φ ⊆ B r) :
    (∫ x, extend (s i) g x * φ x ∂(μ r)) = -(∫ x, extend 1 u x * d φ i x ∂(μ r)) := by
  have hφLp (ξ : Measure X) [IsFiniteMeasureOnCompacts ξ] : MemLp φ 2 ξ :=
    hφ.continuous.memLp_of_hasCompactSupport hφC
  have hDerLp (ξ : Measure X) [IsFiniteMeasureOnCompacts ξ] : MemLp (d φ i) 2 ξ :=
    (d_cont hφ i).memLp_of_hasCompactSupport (hφC.fderiv_apply ℝ (b i))
  let l : X → ℝ := fun x => φ x + s i * φ (R x)
  let q : X → ℝ := fun x => d φ i x + d φ i (R x)
  have hL : MemLp l 2 (ν r) := by
    have hC : HasCompactSupport (φ ∘ R) := hφC.comp_homeomorph reflectHomeo
    have hCR : HasCompactSupport (fun x => s i * φ (R x)) := hC.mul_left
    exact (hφ.continuous.add (continuous_const.mul (hφ.continuous.comp reflectHomeo.continuous)))
      |>.memLp_of_hasCompactSupport (hφC.add hCR)
  have hQ : MemLp q 2 (ν r) := by
    have hC := hφC.fderiv_apply ℝ (b i)
    exact ((d_cont hφ i).add ((d_cont hφ i).comp reflectHomeo.continuous))
      |>.memLp_of_hasCompactSupport (hC.add (hC.comp_homeomorph reflectHomeo))
  have hTL := pair_limit hg hL hgLim
  have hTR := pair_limit hu hQ huLim
  have hEach (k : ℕ) :
      (∫ x, d (a k) i x * l x ∂(ν r)) = -(∫ x, a k x * q x ∂(ν r)) :=
    local_approx_identity hr (ha k) hφ hφC hφB i
  have hBoth := tendsto_nhds_unique hTL
    (hTR.neg.congr' (Eventually.of_forall fun k => (hEach k).symm))
  rw [pair_reflection r (s i) (sign_parity i) hg (hφLp (μ r)),
    pair_reflection r 1 (Or.inl rfl) hu (hDerLp (μ r))]
  simpa only [l, q, one_mul] using hBoth

#eval IO.eprintln "B964:SAME_APPROXIMATING_WEAK_JETS:NOT_PASS"

private theorem mul_coefficient_l2 {r M : ℝ} {c a : X → ℝ}
    (hc : ContinuousOn c (B r)) (ha : MemLp a 2 (ν r))
    (hC : ∀ x ∈ P r, |c x| ≤ M) :
    MemLp (fun x => c x * a x) 2 (ν r) := by
  have hm := (hc.mono inter_subset_left).aestronglyMeasurable (measurable_P r) (μ := m)
  apply (ha.norm.const_mul M).mono' (hm.mul ha.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (measurable_P r)] with x hx
  change ‖c x * a x‖ ≤ M * ‖a x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

private theorem coefficient_reflect (c a : X → ℝ) (e : ℝ) (x : X) :
    c (fold x) * extend e a x = extend e (fun y => c y * a y) x := by
  by_cases hx : 0 ≤ t x
  · have h : fold x = x := by simp [fold, abs_of_nonneg hx]
    simp [extend, hx, h]
  · have h : fold x = R x := by
      simp only [fold, abs_of_neg (lt_of_not_ge hx), sub_neg_eq_add, R, two_mul]
    simp [extend, hx, h]
    ring

private theorem reflected_test_support {φ : X → ℝ} {r : ℝ} (hS : tsupport φ ⊆ B r) :
    tsupport (φ ∘ R) ⊆ B r := by
  have hClosed : IsClosed (R ⁻¹' tsupport φ) := (isClosed_tsupport φ).preimage reflectHomeo.continuous
  have hSub : tsupport (φ ∘ R) ⊆ R ⁻¹' tsupport φ := by
    apply closure_minimal _ hClosed
    intro x hx
    exact subset_closure hx
  intro x hx
  have hRx : R x ∈ B r := hS (hSub hx)
  simpa only [Metric.mem_ball, dist_zero_right, reflect_norm] using hRx

private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

private theorem reflected_equation {r M : ℝ} {C : X → Mat}
    (hC : ∀ i j : Fin 4, ContinuousOn (fun x => C x i j) (B r))
    (hBound : ∀ x ∈ P r, ∀ i j : Fin 4, |C x i j| ≤ M)
    (hBlock : ∀ x ∈ P r, ∀ i : Fin 4, i ≠ n → C x i n = 0 ∧ C x n i = 0)
    {f : X → ℝ} (hf : MemLp f 2 (ν r)) {g : Fin 4 → X → ℝ}
    (hg : ∀ j : Fin 4, MemLp (g j) 2 (ν r))
    (hEq : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B r →
      (∑ i : Fin 4, ∑ j : Fin 4, ∫ x, C x i j * g j x * d ψ i x ∂(ν r)) =
        -(∫ x, f x * ψ x ∂(ν r)))
    {φ : X → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) (hφB : tsupport φ ⊆ B r) :
    (∑ i : Fin 4, ∑ j : Fin 4, ∫ x,
      C (fold x) i j * extend (s j) (g j) x * d φ i x ∂(μ r)) =
      -(∫ x, extend 1 f x * φ x ∂(μ r)) := by
  let ψ : X → ℝ := fun x => φ x + φ (R x)
  have hφR := hφ.comp reflect_contDiff
  have hφRC : HasCompactSupport (φ ∘ R) := hφC.comp_homeomorph reflectHomeo
  have hψ : ContDiff ℝ ∞ ψ := hφ.add hφR
  have hψC : HasCompactSupport ψ := hφC.add hφRC
  have hUnion : tsupport ψ ⊆ tsupport φ ∪ tsupport (φ ∘ R) := by
    apply closure_minimal _ ((isClosed_tsupport φ).union (isClosed_tsupport _))
    intro x hx
    by_contra hOut
    have h₁ : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hOut (Or.inl h))
    have h₂ : φ (R x) = 0 := image_eq_zero_of_notMem_tsupport (f := φ ∘ R)
      (fun h => hOut (Or.inr h))
    exact hx (by simp only [ψ, h₁, h₂, add_zero])
  have hψB := hUnion.trans (union_subset hφB (reflected_test_support hφB))
  have hDiff (i : Fin 4) (x : X) : d ψ i x = d φ i x + s i * d φ i (R x) := by
    have h := ((hφ.differentiable (by simp) x).hasFDerivAt.add
      (hφR.differentiable (by simp) x).hasFDerivAt).fderiv
    have hD := congrArg (fun L : X →L[ℝ] ℝ => L (b i)) h
    change d ψ i x = d φ i x + d (φ ∘ R) i x at hD
    rw [hD, d_reflect hφ]
  have hRead (i j : Fin 4) :
      (∫ x, C (fold x) i j * extend (s j) (g j) x * d φ i x ∂(μ r)) =
        ∫ x, C x i j * g j x * d ψ i x ∂(ν r) := by
    have hp : MemLp (fun x => C x i j * g j x) 2 (ν r) :=
      mul_coefficient_l2 (hC i j) (hg j) (fun x hx => hBound x hx i j)
    have hDLp : MemLp (d φ i) 2 (μ r) :=
      (d_cont hφ i).memLp_of_hasCompactSupport (hφC.fderiv_apply ℝ (b i))
    calc
      _ = ∫ x, extend (s j) (fun y => C y i j * g j y) x * d φ i x ∂(μ r) :=
        integral_congr_ae (Eventually.of_forall fun x => congrArg (· * d φ i x)
          (coefficient_reflect (fun y => C y i j) (g j) (s j) x))
      _ = ∫ x, C x i j * g j x * (d φ i x + s j * d φ i (R x)) ∂(ν r) :=
        pair_reflection r (s j) (sign_parity j) hp hDLp
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (measurable_P r)] with x hx
        rw [hDiff]
        by_cases hi : i = n
        · by_cases hj : j = n
          · subst i
            subst j
            rfl
          · subst i
            simp [(hBlock x hx j hj).2]
        · by_cases hj : j = n
          · subst j
            simp [(hBlock x hx i hi).1]
          · simp [s, hi, hj]
  have hRight : (∫ x, extend 1 f x * φ x ∂(μ r)) = ∫ x, f x * ψ x ∂(ν r) := by
    simpa only [one_mul, ψ] using pair_reflection r 1 (Or.inl rfl) hf
      (hφ.continuous.memLp_of_hasCompactSupport hφC)
  simp_rw [hRead, hRight]
  exact hEq ψ hψ hψC hψB

#eval IO.eprintln "B964:SAME_COEFFICIENTS_AND_FORCING:NOT_PASS"

theorem the_same_neumann_weak_jet_and_forcing_have_their_even_reflected_equation :
let E4 := S4StereographicMetric.E4;
  let m : Measure E4 := volume;
  let b := S4StereographicMetric.basis;
  let n : Fin 4 := 3;
  let t := fun x : E4 => inner ℝ x (b n);
  let R := fun x : E4 => x - (2 * t x) • b n;
  let fold := fun x : E4 => x - (t x - |t x|) • b n;
  let s := fun i : Fin 4 => if i = n then (-1 : ℝ) else 1;
  let E := fun (ε : ℝ) (w : E4 → ℝ) (x : E4) =>
    if 0 ≤ t x then w x else ε * w (R x);
  let d := fun (φ : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ φ x (b i);
  ∀ r : ℝ, 0 < r →
    let B := Metric.ball (0 : E4) r;
    let P := B ∩ {x : E4 | 0 < t x};
    let ν := m.restrict P;
    let μ := m.restrict B;
    ∀ (D : E4 → Matrix (Fin 4) (Fin 4) ℝ) (M : ℝ), 0 ≤ M →
      (∀ i j : Fin 4, ContinuousOn (fun x => D x i j) B) →
      (∀ x ∈ P, ∀ i j : Fin 4, |D x i j| ≤ M) →
      (∀ x ∈ P, ∀ i : Fin 4, i ≠ n → D x i n = 0 ∧ D x n i = 0) →
      ∀ (u f : E4 → ℝ) (g : Fin 4 → E4 → ℝ),
        MemLp u 2 ν → MemLp f 2 ν → (∀ j : Fin 4, MemLp (g j) 2 ν) →
        (∃ a : ℕ → E4 → ℝ, (∀ k : ℕ, ContDiffOn ℝ ∞ (a k) B) ∧
          Tendsto (fun k => eLpNorm (fun x => a k x - u x) 2 ν) atTop (𝓝 0) ∧
          ∀ j : Fin 4, Tendsto (fun k => eLpNorm (fun x => d (a k) j x - g j x) 2 ν) atTop (𝓝 0)) →
        (∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
          (∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, D x i j * g j x * d φ i x ∂ν) =
            -(∫ x : E4, f x * φ x ∂ν)) →
        let ue := E 1 u;
        let ge := fun j : Fin 4 => E (s j) (g j);
        let fe := E 1 f;
        let De := fun x : E4 => D (fold x);
        MemLp ue 2 μ ∧ MemLp fe 2 μ ∧ (∀ j : Fin 4, MemLp (ge j) 2 μ) ∧
        eLpNorm ue 2 μ = (2 : ℝ≥0∞) ^ (1/2 : ℝ) * eLpNorm u 2 ν ∧
        eLpNorm fe 2 μ = (2 : ℝ≥0∞) ^ (1/2 : ℝ) * eLpNorm f 2 ν ∧
        (∀ j : Fin 4, eLpNorm (ge j) 2 μ = (2 : ℝ≥0∞) ^ (1/2 : ℝ) * eLpNorm (g j) 2 ν) ∧
        ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
          (∀ j : Fin 4, (∫ x : E4, ge j x * φ x ∂μ) =
                          -(∫ x : E4, ue x * d φ j x ∂μ)) ∧
          (∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, De x i j * ge j x * d φ i x ∂μ) =
            -(∫ x : E4, fe x * φ x ∂μ)
:= by
  dsimp only
  intro r hr C M _hM hC hBound hBlock u f g hu hf hg hApprox hEq
  obtain ⟨a, ha, huLim, hgLim⟩ := hApprox
  have hU := reflected_norm_l2 r 1 (Or.inl rfl) u hu
  have hF := reflected_norm_l2 r 1 (Or.inl rfl) f hf
  have hG (j : Fin 4) := reflected_norm_l2 r (s j) (sign_parity j) (g j) (hg j)
  refine ⟨hU.1, hF.1, fun j => (hG j).1, hU.2, hF.2, fun j => (hG j).2, ?_⟩
  intro φ hφ hφC hφB
  exact ⟨fun j => reflected_first_jet hr j hu (hg j) a ha huLim (hgLim j) hφ hφC hφB,
    reflected_equation hC hBound hBlock hf hg hEq hφ hφC hφB⟩

#eval IO.eprintln "B964:SOURCE_EOF:NOT_PASS"

end KnotHolonomy.ProofExecution20261113.OriginalNormalReflectionPreservesTheWeakNeumannEquation

