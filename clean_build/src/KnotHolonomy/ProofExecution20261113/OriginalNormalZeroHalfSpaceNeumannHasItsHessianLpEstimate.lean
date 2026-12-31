import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import KnotHolonomy.ProofExecution20261113.FourCoordinateCompactSmoothHessianLp
import KnotHolonomy.ProofExecution20261113.OriginalHalfSpaceReflectionPreservesActualDivCurlAndNeumannJets

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal NNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalZeroHalfSpaceNeumannHasItsHessianLpEstimate


open scoped Convolution Pointwise

#eval IO.eprintln "B956:START:NOT_PASS"

private abbrev X := S4StereographicMetric.E4
private abbrev vol : Measure X := volume
private abbrev b := S4StereographicMetric.basis
private abbrev n : Fin 4 := 3
private abbrev height (x : X) : ℝ := inner ℝ x (b n)
private abbrev P : Set X := {x | 0 ≤ height x}
private abbrev Ppos : Set X := {x | 0 < height x}
private abbrev R (x : X) : X := x - (2 * height x) • b n
private abbrev sign (i : Fin 4) : ℝ := if i = n then -1 else 1
private abbrev D (a : X → ℝ) (i : Fin 4) (x : X) : ℝ := fderiv ℝ a x (b i)
private abbrev lap (a : X → ℝ) (x : X) : ℝ := ∑ i : Fin 4, D (D a i) i x

private def extend (η : ℝ) (a : X → ℝ) (x : X) : ℝ := by
  classical
  exact if x ∈ P then a x else η * a (R x)

private abbrev moment (p : ℝ) (a : X → ℝ) (μ : Measure X) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (|a x| ^ p) ∂μ

private def Weak (a aD : X → ℝ) (i : Fin 4) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Integrable (fun x => aD x * φ x) vol ∧ Integrable (fun x => a x * D φ i x) vol ∧
    (∫ x, aD x * φ x ∂vol) = -(∫ x, a x * D φ i x ∂vol)

private theorem reflect_preserves : MeasurePreserving R vol vol :=
  OriginalHalfSpaceReflectionPreservesActualDivCurlAndNeumannJets.the_original_half_space_reflection_preserves_its_normal_zero_weak_jets.1

private theorem reflect_values (x : X) : R (R x) = x ∧ height (R x) = -height x :=
  OriginalHalfSpaceReflectionPreservesActualDivCurlAndNeumannJets.the_original_half_space_reflection_preserves_its_normal_zero_weak_jets.2.1 x

private theorem plane_null : vol {x | height x = 0} = 0 :=
  OriginalHalfSpaceReflectionPreservesActualDivCurlAndNeumannJets.the_original_half_space_reflection_preserves_its_normal_zero_weak_jets.2.2.1

private theorem height_continuous : Continuous height := continuous_id.inner continuous_const

private def reflectHomeo : X ≃ₜ X where
  toFun := R
  invFun := R
  left_inv := fun x => (reflect_values x).1
  right_inv := fun x => (reflect_values x).1
  continuous_toFun := continuous_id.sub ((continuous_const.mul height_continuous).smul continuous_const)
  continuous_invFun := continuous_id.sub ((continuous_const.mul height_continuous).smul continuous_const)

private theorem measurable_P : MeasurableSet P :=
  measurableSet_le measurable_const height_continuous.measurable

private theorem reflect_half : MeasurePreserving R (vol.restrict Pᶜ) (vol.restrict P) := by
  have hPre : R ⁻¹' Ppos = Pᶜ := by
    ext x
    change 0 < height (R x) ↔ ¬0 ≤ height x
    rw [(reflect_values x).2, neg_pos, not_le]
  have hSame : Ppos =ᵐ[vol] P := by
    have hNot : ∀ᵐ x ∂vol, height x ≠ 0 := ae_iff.mpr (by simpa only [not_ne_iff] using plane_null)
    filter_upwards [hNot] with x hx
    apply propext
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm hx)⟩
  rw [← Measure.restrict_congr_set hSame, ← hPre]
  exact reflect_preserves.restrict_preimage (measurableSet_lt measurable_const height_continuous.measurable)

private theorem moment_reflection (p η : ℝ) (hη : η = 1 ∨ η = -1) (a : X → ℝ) :
    moment p (extend η a) vol = 2 * moment p a (vol.restrict P) := by
  calc
    _ = moment p (extend η a) (vol.restrict P) + moment p (extend η a) (vol.restrict Pᶜ) := by
      rw [← lintegral_add_measure, Measure.restrict_add_restrict_compl measurable_P]
    _ = moment p a (vol.restrict P) + moment p a (vol.restrict P) := by
      congr 1
      · apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurable_P] with x hx
        simp [extend, hx]
      · calc
          _ = moment p (a ∘ R) (vol.restrict Pᶜ) := by
            apply lintegral_congr_ae
            filter_upwards [ae_restrict_mem measurable_P.compl] with x hx
            have hx' : x ∉ P := hx
            rcases hη with rfl | rfl <;> simp [extend, hx']
          _ = _ := reflect_half.lintegral_comp_emb reflectHomeo.measurableEmbedding
            (fun x => ENNReal.ofReal (|a x| ^ p))
    _ = _ := (two_mul _).symm

private theorem reflection_data {a : X → ℝ} (hC : Continuous a) (hS : HasCompactSupport a)
    (η : ℝ) (hη : η = 1 ∨ η = -1) :
    Measurable (extend η a) ∧ HasCompactSupport (extend η a) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x : X, ‖extend η a x‖ ≤ M := by
  classical
  have hR : HasCompactSupport (a ∘ R) := hS.comp_homeomorph reflectHomeo
  have hExt : HasCompactSupport (extend η a) := by
    apply (hS.isCompact.union hR.isCompact).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _ |>.union (isClosed_tsupport _))
    intro x hx
    by_contra hOut
    have h₁ : a x = 0 := image_eq_zero_of_notMem_tsupport (fun hz => hOut (Or.inl hz))
    have h₂ : a (R x) = 0 := image_eq_zero_of_notMem_tsupport (f := a ∘ R)
      (fun hz => hOut (Or.inr hz))
    by_cases hP : x ∈ P <;> exact hx (by simp [extend, hP, h₁, h₂])
  obtain ⟨M, hM⟩ := (hS.isCompact.image hC.norm).bddAbove
  have hBound (x : X) : ‖a x‖ ≤ max 0 M := by
    by_cases h : x ∈ tsupport a
    · exact (hM ⟨x, h, rfl⟩).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport h, norm_zero]
      exact le_max_left _ _
  refine ⟨Measurable.piecewise measurable_P hC.measurable
      (measurable_const.mul (hC.measurable.comp reflect_preserves.measurable)),
    hExt, max 0 M, le_max_left _ _, fun x => ?_⟩
  by_cases hP : x ∈ P
  · simpa [extend, hP] using hBound x
  · rcases hη with rfl | rfl <;> simpa [extend, hP] using hBound (R x)

private theorem sign_parity (i : Fin 4) : sign i = 1 ∨ sign i = -1 := by
  by_cases h : i = n <;> simp [sign, h]

private theorem signs_parity (i j : Fin 4) : sign i * sign j = 1 ∨ sign i * sign j = -1 := by
  rcases sign_parity i with hi | hi <;> rcases sign_parity j with hj | hj <;> simp [hi, hj]

#eval IO.eprintln "B956:EXACT_REFLECTED_MOMENT:NOT_PASS"

private def bump (k : ℕ) : ContDiffBump (0 : X) where
  rIn := (1 / ((k : ℝ) + 1)) / 2
  rOut := 1 / ((k : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

private abbrev kernel (k : ℕ) : X → ℝ := (bump k).normed vol
private abbrev bilinear : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
private abbrev avg (k : ℕ) (a : X → ℝ) : X → ℝ :=
  kernel k ⋆[bilinear, vol] a

private theorem convolution_reversed (k : ℕ) (a : X → ℝ) :
    avg k a = a ⋆[bilinear, vol] kernel k := by
  have hs : bilinear.flip = bilinear := by
    apply ContinuousLinearMap.ext
    intro r
    apply ContinuousLinearMap.ext
    intro s
    exact mul_comm s r
  exact convolution_symm bilinear hs

private theorem avg_integral (k : ℕ) (a : X → ℝ) (x : X) :
    avg k a x = ∫ y, a y * kernel k (x - y) ∂vol := by
  rw [convolution_reversed]
  rfl

private theorem avg_smooth (k : ℕ) {a : X → ℝ} (ha : Integrable a vol) :
    ContDiff ℝ ∞ (avg k a) :=
  ((bump k).hasCompactSupport_normed (μ := vol)).contDiff_convolution_left bilinear
    (bump k).contDiff_normed ha.locallyIntegrable

private abbrev enclosure (a : X → ℝ) : Set X := Metric.closedBall (0 : X) 1 + tsupport a

private theorem enclosure_compact {a : X → ℝ} (ha : HasCompactSupport a) :
    IsCompact (enclosure a) := (isCompact_closedBall _ _).add ha.isCompact

private theorem avg_support (k : ℕ) {a : X → ℝ} (ha : HasCompactSupport a) :
    tsupport (avg k a) ⊆ enclosure a := by
  apply closure_minimal _ (enclosure_compact ha).isClosed
  refine (support_convolution_subset (L := bilinear) (μ := vol)).trans (Set.add_subset_add ?_ subset_closure)
  rw [(bump k).support_normed_eq]
  apply Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall _)
  change 1 / ((k : ℝ) + 1) ≤ 1
  exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg _))

private theorem bounded_avg (k : ℕ) {a : X → ℝ} (ha : Measurable a)
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ x : X, ‖a x‖ ≤ M) (x : X) :
    ‖avg k a x‖ ≤ M := by
  have h : dist (avg k a x) 0 ≤ M :=
    dist_convolution_le (μ := vol) (x₀ := x) (z₀ := (0 : ℝ)) hM (by rw [(bump k).support_normed_eq]) (bump k).nonneg_normed
      (bump k).integral_normed ha.aestronglyMeasurable (fun y _ => by simpa using hBound y)
  simpa using h

private theorem integrable_of_bounds {a : X → ℝ} (hA : Measurable a) (hC : HasCompactSupport a)
    (M : ℝ) (hM : ∀ x : X, ‖a x‖ ≤ M) : Integrable a vol :=
  memLp_one_iff_integrable.mp (hC.memLp_of_bound hA.aestronglyMeasurable M (Eventually.of_forall hM))

private theorem avg_moment_limit {p : ℝ} (hp : 0 < p) {a : X → ℝ}
    (hA : Measurable a) (hC : HasCompactSupport a) (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ x : X, ‖a x‖ ≤ M) :
    Tendsto (fun k => moment p (avg k a) vol) atTop (𝓝 (moment p a vol)) := by
  classical
  have hInt := integrable_of_bounds hA hC M hBound
  have hCap := enclosure_compact hC
  let bound : X → ℝ≥0∞ := (enclosure a).indicator (fun _ => ENNReal.ofReal (M ^ p))
  have hPower : Continuous (fun r : ℝ => ENNReal.ofReal (|r| ^ p)) :=
    ENNReal.continuous_ofReal.comp ((Real.continuous_rpow_const hp.le).comp continuous_abs)
  apply tendsto_lintegral_of_dominated_convergence bound
  · intro k
    exact (hPower.comp (avg_smooth k hInt).continuous).measurable
  · intro k
    filter_upwards with x
    by_cases hx : x ∈ enclosure a
    · simp only [bound, Set.indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _)
        (bounded_avg k hA hM hBound x) hp.le)
    · have hZero := image_eq_zero_of_notMem_tsupport (f := avg k a)
        (fun h => hx (avg_support k hC h))
      simp [bound, hx, hZero, Real.zero_rpow hp.ne']
  · rw [show bound = (enclosure a).indicator (fun _ => ENNReal.ofReal (M ^ p)) from rfl,
      lintegral_indicator hCap.measurableSet, lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCap.measure_ne_top
  · have hRad : Tendsto (fun k => (bump k).rOut) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hRatio : ∀ᶠ k in atTop, (bump k).rOut ≤ 2 * (bump k).rIn :=
      Eventually.of_forall fun k => by dsimp [bump]; linarith only
    have hAE := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      hRad hRatio hInt.locallyIntegrable
    exact hAE.mono fun x hx => hPower.continuousAt.tendsto.comp hx

#eval IO.eprintln "B956:MOMENT_DOMINATED_CONVERGENCE:NOT_PASS"

private theorem derivative_avg (k : ℕ) {a aD : X → ℝ} (ha : Integrable a vol)
    {i : Fin 4} (hw : Weak a aD i) :
    D (avg k a) i = avg k aD := by
  have hKernel : ContDiff ℝ ∞ (kernel k) := (bump k).contDiff_normed
  have hKernel₁ : ContDiff ℝ 1 (kernel k) := hKernel.of_le (by simp)
  have hKC : HasCompactSupport (kernel k) := (bump k).hasCompactSupport_normed
  funext x
  let φ := fun y : X => kernel k (x - y)
  have hφ : ContDiff ℝ ∞ φ := hKernel.comp (contDiff_const.sub contDiff_id)
  have hφC : HasCompactSupport φ := hKC.comp_homeomorph (Homeomorph.subLeft x)
  have hφD (y : X) : D φ i y = -D (kernel k) i (x - y) := by
    have hShift : HasFDerivAt (fun z : X => x - z) (-ContinuousLinearMap.id ℝ X) y := by
      exact (hasFDerivAt_id y).const_sub x
    have hD := ((hKernel.differentiable (by simp) (x - y)).hasFDerivAt.comp y hShift).fderiv
    change fderiv ℝ ((kernel k) ∘ (fun z : X => x - z)) y (b i) = _
    rw [hD]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply, map_neg]
  have hTest := (hw φ hφ hφC).2.2
  simp only [hφD, mul_neg, integral_neg, neg_neg] at hTest
  have hCalc :
      D (avg k a) i x = (a ⋆[bilinear, vol] D (kernel k) i) x := by
    unfold D
    rw [convolution_reversed, (hKC.hasFDerivAt_convolution_right bilinear ha.locallyIntegrable hKernel₁ x).fderiv]
    exact convolution_precompR_apply (L := bilinear) ha.locallyIntegrable (hKC.fderiv ℝ)
      (hKernel₁.continuous_fderiv one_ne_zero) x (b i)
  rw [hCalc, avg_integral k aD]
  simpa only [convolution_lsmul, smul_eq_mul, φ] using hTest.symm

private theorem avg_finite_sum (k : ℕ) (a : Fin 4 → X → ℝ)
    (ha : ∀ i, Integrable (a i) vol) (x : X) :
    avg k (fun y => ∑ i : Fin 4, a i y) x = ∑ i : Fin 4, avg k (a i) x := by
  have hKC : HasCompactSupport (kernel k) := (bump k).hasCompactSupport_normed
  calc
    _ = ∫ y, (∑ i : Fin 4, a i y) * kernel k (x - y) ∂vol := avg_integral _ _ _
    _ = ∫ y, ∑ i : Fin 4, a i y * kernel k (x - y) ∂vol :=
      integral_congr_ae (Eventually.of_forall fun _ => Finset.sum_mul _ _ _)
    _ = ∑ i : Fin 4, ∫ y, a i y * kernel k (x - y) ∂vol :=
      integral_finsetSum _ fun i _ =>
        hKC.convolutionExists_right bilinear (ha i).locallyIntegrable (bump k).continuous_normed x
    _ = _ := Finset.sum_congr rfl (fun i _ => (avg_integral k (a i) x).symm)

#eval IO.eprintln "B956:EXACT_MOLLIFIED_WEAK_JETS:NOT_PASS"

private abbrev coefficient (p : ℝ) : ℝ≥0∞ :=
  let A := (36 / (2 * Real.pi ^ 2)) * (32 : ℝ)
  let C := A * (2 * vol.real (Metric.ball (0 : X) 1))
  let q : ℝ := p / (p - 1)
  let K : ℝ := q * (2 * (689 + 4 * C) / (q - 1) + 4 / (2 - q))
  ENNReal.ofReal (K ^ (p / q))

private theorem half_space_estimate (u : X → ℝ) (hu : ContDiff ℝ 2 u) (hUC : HasCompactSupport u)
    (hN : ∀ x : X, height x = 0 → D u n x = 0)
    (p : ℝ) (hp : 2 < p) (i j : Fin 4) :
    MemLp (lap u) (ENNReal.ofReal p) (vol.restrict P) ∧
    MemLp (D (D u i) j) (ENNReal.ofReal p) (vol.restrict P) ∧
    moment p (D (D u i) j) (vol.restrict P) ≤ coefficient p * moment p (lap u) (vol.restrict P) := by
  have hDu (l : Fin 4) : ContDiff ℝ 1 (D u l) :=
    (ContinuousLinearMap.apply ℝ ℝ (b l)).contDiff.comp (hu.fderiv_right (by norm_num))
  have hDC (l : Fin 4) : HasCompactSupport (D u l) := hUC.fderiv_apply ℝ (b l)
  have hD₂ (l m : Fin 4) : Continuous (D (D u l) m) :=
    ((hDu l).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hD₂C (l m : Fin 4) : HasCompactSupport (D (D u l) m) := (hDC l).fderiv_apply ℝ (b m)
  have hLapC : Continuous (lap u) := continuous_finsetSum _ fun l _ => hD₂ l l
  have hLapS : HasCompactSupport (lap u) := by
    apply hUC.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hout
    apply hx
    apply Finset.sum_eq_zero
    intro l _
    have hSub : tsupport (D (D u l) l) ⊆ tsupport u :=
      (tsupport_fderiv_apply_subset ℝ (b l)).trans (tsupport_fderiv_apply_subset ℝ (b l))
    exact image_eq_zero_of_notMem_tsupport fun h => hout (hSub h)
  have hLapLp : MemLp (lap u) (ENNReal.ofReal p) (vol.restrict P) :=
    (hLapC.memLp_of_hasCompactSupport (μ := vol) hLapS).mono_measure Measure.restrict_le_self
  have hD₂Lp : MemLp (D (D u i) j) (ENNReal.ofReal p) (vol.restrict P) :=
    ((hD₂ i j).memLp_of_hasCompactSupport (μ := vol) (hD₂C i j)).mono_measure Measure.restrict_le_self
  refine ⟨hLapLp, hD₂Lp, ?_⟩

  let uE := extend 1 u
  let g (l : Fin 4) := extend (sign l) (D u l)
  let J (l m : Fin 4) := extend (sign l * sign m) (D (D u l) m)
  let F := extend 1 (lap u)
  have hJ (l m : Fin 4) := reflection_data (hD₂ l m) (hD₂C l m) (sign l * sign m) (signs_parity l m)
  obtain ⟨hUM, hUS, M₀, _, hU₀⟩ := reflection_data hu.continuous hUC 1 (Or.inl rfl)
  obtain ⟨hFM, hFS, MF, hMF, hFBound⟩ := reflection_data hLapC hLapS 1 (Or.inl rfl)
  have hIntU : Integrable uE vol := integrable_of_bounds hUM hUS M₀ hU₀
  have hIntG (l : Fin 4) : Integrable (g l) vol := by
    obtain ⟨ha, hc, C, _, hbound⟩ :=
      reflection_data (hDu l).continuous (hDC l) (sign l) (sign_parity l)
    exact integrable_of_bounds ha hc C hbound
  have hIntJ (l m : Fin 4) : Integrable (J l m) vol := by
    obtain ⟨ha, hc, C, _, hbound⟩ := hJ l m
    exact integrable_of_bounds ha hc C hbound
  have hNeumann :=
    OriginalHalfSpaceReflectionPreservesActualDivCurlAndNeumannJets.the_original_half_space_reflection_preserves_its_normal_zero_weak_jets.2.2.2.2.2.1
      u hu hUC hN
  have hValue (l : Fin 4) : Weak uE (g l) l := hNeumann.1 l
  have hJet (l m : Fin 4) : Weak (g l) (J l m) m := hNeumann.2.1 l m
  have hTrace : (fun x => ∑ l : Fin 4, J l l x) = F := funext hNeumann.2.2
  have hMoll1 (k : ℕ) (l : Fin 4) : D (avg k uE) l = avg k (g l) :=
    derivative_avg k hIntU (hValue l)
  have hMoll2 (k : ℕ) (l m : Fin 4) : D (D (avg k uE) l) m = avg k (J l m) := by
    rw [hMoll1]
    exact derivative_avg k (hIntG l) (hJet l m)
  have hMollLap (k : ℕ) : lap (avg k uE) = avg k F := by
    funext x
    change (∑ l : Fin 4, D (D (avg k uE) l) l x) = avg k F x
    calc
      _ = ∑ l : Fin 4, avg k (J l l) x :=
        Finset.sum_congr rfl fun l _ => congrFun (hMoll2 k l l) x
      _ = avg k (fun y => ∑ l : Fin 4, J l l y) x :=
        (avg_finite_sum k (fun l => J l l) (fun l => hIntJ l l) x).symm
      _ = _ := congrArg (fun a => avg k a x) hTrace

  have hSmoothBound (k : ℕ) :
      moment p (avg k (J i j)) vol ≤ coefficient p * moment p (avg k F) vol := by
    have hCompact : HasCompactSupport (avg k uE) :=
      (enclosure_compact hUS).of_isClosed_subset (isClosed_tsupport _) (avg_support k hUS)
    have h :=
      (FourCoordinateCompactSmoothHessianLp.original_compact_smooth_hessian_strong_above_two
        (avg k uE) (avg_smooth k hIntU) hCompact p hp i j).2.2
    change moment p (D (D (avg k uE) i) j) vol ≤
      coefficient p * moment p (lap (avg k uE)) vol at h
    rw [hMoll2, hMollLap] at h
    exact h
  have hp₀ : 0 < p := by linarith
  obtain ⟨hJM, hJS, MJ, hMJ, hJBound⟩ := hJ i j
  have hLimJ : Tendsto (fun k => moment p (avg k (J i j)) vol) atTop (𝓝 (moment p (J i j) vol)) :=
    avg_moment_limit hp₀ hJM hJS MJ hMJ hJBound
  have hLimF : Tendsto (fun k => moment p (avg k F) vol) atTop (𝓝 (moment p F vol)) :=
    avg_moment_limit hp₀ hFM hFS MF hMF hFBound
  have hBound : moment p (J i j) vol ≤ coefficient p * moment p F vol :=
    le_of_tendsto_of_tendsto' hLimJ
      ((ENNReal.continuous_const_mul (by exact ENNReal.ofReal_ne_top)).continuousAt.tendsto.comp hLimF)
      hSmoothBound
  change moment p (extend (sign i * sign j) (D (D u i) j)) vol ≤
    coefficient p * moment p (extend 1 (lap u)) vol at hBound
  rw [moment_reflection p _ (signs_parity i j), moment_reflection p 1 (Or.inl rfl)] at hBound
  have hTwo : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by simp)
  calc
    _ = (2 : ℝ≥0∞)⁻¹ * (2 * moment p (D (D u i) j) (vol.restrict P)) := by
      rw [← mul_assoc, hTwo, one_mul]
    _ ≤ (2 : ℝ≥0∞)⁻¹ * (coefficient p * (2 * moment p (lap u) (vol.restrict P))) := by
      gcongr
    _ = _ := by rw [mul_left_comm (2 : ℝ≥0∞)⁻¹ (coefficient p),
      ← mul_assoc (2 : ℝ≥0∞)⁻¹ 2, hTwo, one_mul]

theorem the_actual_normal_zero_half_space_has_the_same_Hessian_lp_estimate :
let E4 := S4StereographicMetric.E4;
  let μ : Measure E4 := volume;
  let b := S4StereographicMetric.basis;
  let n : Fin 4 := 3;
  let t := fun x : E4 => inner ℝ x (b n);
  let P : Set E4 := {x | 0 ≤ t x};
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let Δ := fun (u : E4 → ℝ) (x : E4) => ∑ i : Fin 4, d (d u i) i x;
  let A := (36 / (2 * Real.pi ^ 2)) * (32 : ℝ);
  let C := A * (2 * μ.real (Metric.ball (0 : E4) 1));
  ∀ u : E4 → ℝ, ContDiff ℝ 2 u → HasCompactSupport u →
    (∀ x : E4, t x = 0 → d u n x = 0) →
    ∀ p : ℝ, 2 < p → ∀ i j : Fin 4,
      let q : ℝ := p / (p - 1);
      let K : ℝ := q * (2 * (689 + 4 * C) / (q - 1) + 4 / (2 - q));
      MemLp (Δ u) (ENNReal.ofReal p) (μ.restrict P) ∧
      MemLp (d (d u i) j) (ENNReal.ofReal p) (μ.restrict P) ∧
      (∫⁻ x : E4, ENNReal.ofReal (|d (d u i) j x| ^ p) ∂(μ.restrict P)) ≤
        ENNReal.ofReal (K ^ (p / q)) *
          ∫⁻ x : E4, ENNReal.ofReal (|Δ u x| ^ p) ∂(μ.restrict P)
:= by
  exact half_space_estimate

#eval IO.eprintln "B956:SOURCE_EOF:NOT_PASS"

end KnotHolonomy.ProofExecution20261113.OriginalNormalZeroHalfSpaceNeumannHasItsHessianLpEstimate

