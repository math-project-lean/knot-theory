import KnotHolonomy.ProofExecution20261113.SpatialWeakCurlDivKillsItsActualLaplacianTests
import KnotHolonomy.ProofExecution20261113.SpatialRestrictedLpHasItsActualConvolutionDerivatives
import KnotHolonomy.ProofExecution20261113.SpatialRestrictedLpHasItsActualMollifierLimit
import KnotHolonomy.ProofExecution20261113.SpatialHarmonicValuesControlTheirActualInteriorGradient

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal BigOperators Topology
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SpatialWeakAxisRowsHaveTheirActualMollifiedHarmonicLimits

def ExpectedWholeB2417 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let μ := (volume : Measure E)
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  let D := fun (i : Fin 3) (f : E → ℝ) (x : E) => fderiv ℝ f x (basis i)
  ∀ (O W A : Set E), IsOpen O → IsCompact (closure O) → IsOpen W → W ⊆ O →
    MeasurableSet A → A ⊆ W →
    ∀ (b : ℝ), 0 < b → (∀ x ∈ W, Metric.closedBall x b ⊆ O) →
      ∀ (χ : E → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ W →
        (∀ x ∈ A, χ x = 1) →
        let ν := μ.restrict O
        let νA := μ.restrict A
        ∀ (u : Lp E 2 ν),
          (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
            (∀ i j : Fin 3,
              (∫ x, (u x j * D i φ x - u x i * D j φ x) ∂ν) = 0) ∧
            (∫ x, ∑ i : Fin 3, u x i * D i φ x ∂ν) = 0) →
          ∀ (r : ℕ → ℝ) (κ : ℕ → E → ℝ),
            (∀ n, 0 < r n ∧ r n ≤ b) → Tendsto r atTop (𝓝 0) →
            (∀ n, ContDiff ℝ ∞ (κ n) ∧ (∀ y, 0 ≤ κ n y) ∧
              tsupport (κ n) ⊆ Metric.closedBall (0 : E) (r n) ∧ (∫ y, κ n y ∂μ) = 1) →
            let U := fun (n : ℕ) (x : E) =>
              (WithLp.toLp 2 (fun j : Fin 3 => ∫ y, u y j * κ n (x - y) ∂ν) : E)
            (∀ n, ContDiff ℝ ∞ (U n)) ∧
            (∀ n x, x ∈ W →
              (∀ i j : Fin 3, D i (fun z => U n z j) x = D j (fun z => U n z i) x) ∧
              (∑ i : Fin 3, D i (fun z => U n z i) x) = 0 ∧
              ∀ j : Fin 3, (∑ i : Fin 3, D i (D i (fun z => U n z j)) x) = 0) ∧
            ∃ (uA : Lp E 2 νA) (sU : ℕ → Lp E 2 νA)
              (h : ℕ → Fin 3 → Fin 3 → Lp ℝ 2 νA),
              (⇑uA =ᵐ[νA] ⇑u) ∧
              (∀ n, ⇑(sU n) =ᵐ[νA] U n) ∧ Tendsto sU atTop (𝓝 uA) ∧
              (∀ n i j, ⇑(h n i j) =ᵐ[νA] D i (fun z => U n z j)) ∧
              ∀ i j, CauchySeq (fun n => h n i j)

open scoped NNReal

set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev vol : Measure Space := volume
private abbrev axis := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev direction (i : Fin 3) (f : Space → ℝ) (x : Space) := fderiv ℝ f x (axis i)

private theorem smooth_partial {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (direction i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem direction_sub {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin 3) :
    direction i (fun x => f x - g x) = fun x => direction i f x - direction i g x := by
  funext x
  unfold direction
  rw [fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x), sub_apply]

private theorem shifted_support {O W : Set Space} {b r : ℝ} (hrb : r ≤ b)
    (hBuffer : ∀ x ∈ W, Metric.closedBall x b ⊆ O)
    {k : Space → ℝ} (hk : tsupport k ⊆ Metric.closedBall (0 : Space) r)
    (x : Space) (hx : x ∈ W) : tsupport (fun y => k (x - y)) ⊆ O := by
  have hh : tsupport (fun y => k (x - y)) ⊆ (fun y : Space => x - y) ⁻¹' tsupport k :=
    tsupport_comp_subset_preimage k (continuous_const.sub continuous_id)
  intro y hy
  apply hBuffer x hx
  have hb : ‖x-y‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hk (hh hy)
  change dist y x ≤ b
  rw [dist_comm y x, dist_eq_norm]
  exact hb.trans hrb

private def liftAxis (j : Fin 3) : ℝ →L[ℝ] Space :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (axis j)

private def rebuild (μ : Measure Space) (u : Fin 3 → Lp ℝ 2 μ) : Lp Space 2 μ :=
  ∑ j : Fin 3, (liftAxis j).compLpL 2 μ (u j)

private theorem rebuild_readback {μ : Measure Space} (u : Fin 3 → Lp ℝ 2 μ) :
    ⇑(rebuild μ u) =ᵐ[μ] fun x => (WithLp.toLp 2 (fun j : Fin 3 => u j x) : Space) := by
  have hAxis : ∀ᵐ x ∂μ, ∀ j : Fin 3,
      ((liftAxis j).compLpL 2 μ (u j)) x = u j x • axis j :=
    Filter.eventually_all.2 fun j =>
      ((liftAxis j).coeFn_compLpL (u j)).mono fun x hx => by
        simpa only [liftAxis, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] using hx
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun j : Fin 3 => (liftAxis j).compLpL 2 μ (u j)), hAxis] with x hsum hx
  calc
    rebuild μ u x = ∑ j : Fin 3, ((liftAxis j).compLpL 2 μ (u j)) x := hsum
    _ = ∑ j : Fin 3, u j x • axis j := Finset.sum_congr rfl (fun j _ => hx j)
    _ = _ := (axis.sum_repr (WithLp.toLp 2 (fun j : Fin 3 => u j x) : Space))

private theorem memLp_two_iff_sq_integrable {μ : Measure Space} {f : Space → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    MemLp f 2 μ ↔ Integrable (fun x => f x ^ 2) μ := by
  have h := memLp_norm_rpow_iff (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞))
    hf (by norm_num) (by norm_num)
  have hp : (2 : ℝ≥0∞) / 2 = 1 := ENNReal.div_self (by norm_num) (by norm_num)
  have hfun : (fun x => ‖f x‖ ^ (2 : ℝ≥0∞).toReal) = fun x => f x ^ 2 := by
    funext x
    simp [Real.norm_eq_abs, sq_abs]
  rw [hfun, hp, memLp_one_iff_integrable] at h
  exact h.symm

private theorem memLp_on_local_set {O A : Set Space} (hCO : IsCompact (closure O)) (hAO : A ⊆ O)
    {f : Space → ℝ} (hf : Continuous f) : MemLp f 2 (vol.restrict A) :=
  (memLp_two_iff_sq_integrable hf.aestronglyMeasurable).2
    (((hf.pow 2).continuousOn.integrableOn_compact hCO).mono_set (hAO.trans subset_closure))

private theorem norm_sq_from_readback {μ : Measure Space} {f : Space → ℝ}
    (u : Lp ℝ 2 μ) (hf : ⇑u =ᵐ[μ] f) : ‖u‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  have hm : MemLp f 2 μ := by
    change eLpNorm f 2 μ < (⊤ : ℝ≥0∞)
    rw [← eLpNorm_congr_ae hf]
    exact Lp.memLp u
  have hPow : (eLpNorm f 2 μ) ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hm.aestronglyMeasurable
  have hIntegral : (∫ x, f x ^ 2 ∂μ) = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg (f x))
      ((memLp_two_iff_sq_integrable hm.aestronglyMeasurable).1 hm).aestronglyMeasurable]
    congr 1
    apply lintegral_congr
    intro x
    rw [ENNReal.rpow_two, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
  rw [Lp.norm_def, eLpNorm_congr_ae hf, ← Real.rpow_two ((eLpNorm f 2 μ).toReal),
    ENNReal.toReal_rpow, hPow, ← hIntegral]

private theorem square_bound_preserves_cauchy {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    (a : ℕ → F) (b : ℕ → G) (C : ℝ) (hC : 0 ≤ C) (hb : CauchySeq b)
    (hEstimate : ∀ m n, ‖a m - a n‖ ^ 2 ≤ C * ‖b m - b n‖ ^ 2) :
    CauchySeq a := by
  have hScale : 0 < C + 1 := by linarith
  have hSquare : C ≤ (C + 1) ^ 2 := by nlinarith [sq_nonneg C]
  have hNorm (m n : ℕ) : ‖a m - a n‖ ≤ (C + 1) * ‖b m - b n‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hScale.le (norm_nonneg _))).1
    calc
      ‖a m - a n‖ ^ 2 ≤ C * ‖b m - b n‖ ^ 2 := hEstimate m n
      _ ≤ (C + 1) ^ 2 * ‖b m - b n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hSquare (sq_nonneg _)
      _ = ((C + 1) * ‖b m - b n‖) ^ 2 := (mul_pow _ _ _).symm
  apply Metric.cauchySeq_iff.2
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.1 hb (ε / (C + 1)) (div_pos hε hScale)
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  apply (hNorm m n).trans_lt
  have hSmall := hN m hm n hn
  rw [dist_eq_norm] at hSmall
  simpa only [mul_comm] using (lt_div_iff₀ hScale).mp hSmall

/-- The same restricted weak field yields smooth closed, co-closed, harmonic
mollifications, and the scalar interior estimate controls their first rows. -/
theorem the_same_spatial_weak_axis_rows_have_their_actual_mollified_harmonic_limits :
    ExpectedWholeB2417 := by
  classical
  intro O W A hO hCO hW hWO hA hAW b _hb hBuffer χ hχ hχK hχW hχOne
    ν νA u hWeak r κ hr hrt hκ U
  let F (n : ℕ) (j : Fin 3) (x : Space) := ∫ y, u y j * κ n (x-y) ∂ν
  let coord (j : Fin 3) : Lp ℝ 2 ν := (EuclideanSpace.proj (𝕜 := ℝ) j).compLpL 2 ν u
  have hCoord (j : Fin 3) : ⇑(coord j) =ᵐ[ν] fun y => u y j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).coeFn_compLpL u
  have hκK (n : ℕ) : HasCompactSupport (κ n) :=
    (isCompact_closedBall (0 : Space) (r n)).of_isClosed_subset
      (isClosed_tsupport _) (hκ n).2.2.1
  have hConv (n : ℕ) (j : Fin 3) :
      ContDiff ℝ ∞ (F n j) ∧
      ∀ x : Space, ∀ i k : Fin 3,
        Integrable (fun y => u y j * direction i (κ n) (x-y)) ν ∧
        Integrable (fun y => u y j * direction i (direction k (κ n)) (x-y)) ν ∧
        direction i (F n j) x = (∫ y, u y j * direction i (κ n) (x-y) ∂ν) ∧
        direction i (direction k (F n j)) x =
          (∫ y, u y j * direction i (direction k (κ n)) (x-y) ∂ν) := by
    have hSource :=
      SpatialRestrictedLpHasItsActualConvolutionDerivatives.the_spatial_restricted_lp_has_its_actual_convolution_derivatives
        O hO hCO (coord j) (κ n) (hκ n).1 (hκK n)
    let G (x : Space) := ∫ y, coord j y * κ n (x-y) ∂ν
    have hGF : G = F n j := by
      funext x
      apply integral_congr_ae
      exact (hCoord j).mono fun y hy => congrArg (fun s : ℝ => s * κ n (x-y)) hy
    refine ⟨hGF ▸ hSource.1, ?_⟩
    intro x i k
    have h1 : (fun y => coord j y * direction i (κ n) (x-y)) =ᵐ[ν]
        fun y => u y j * direction i (κ n) (x-y) :=
      (hCoord j).mono fun y hy => congrArg (fun s : ℝ => s * direction i (κ n) (x-y)) hy
    have h2 : (fun y => coord j y * direction i (direction k (κ n)) (x-y)) =ᵐ[ν]
        fun y => u y j * direction i (direction k (κ n)) (x-y) :=
      (hCoord j).mono fun y hy => congrArg (fun s : ℝ => s * direction i (direction k (κ n)) (x-y)) hy
    have hs := ((hSource.2.1 x).2 i k)
    refine ⟨hs.1.congr h1, hs.2.1.congr h2, ?_, ?_⟩
    · rw [← hGF]
      exact hs.2.2.1.trans (integral_congr_ae h1)
    · rw [← hGF]
      exact hs.2.2.2.trans (integral_congr_ae h2)
  have hPhysical (n : ℕ) (x : Space) (hx : x ∈ W) :
      (∀ i j : Fin 3, direction i (F n j) x = direction j (F n i) x) ∧
      (∑ i : Fin 3, direction i (F n i) x) = 0 ∧
      ∀ j : Fin 3, (∑ i : Fin 3, direction i (direction i (F n j)) x) = 0 := by
    have hShift : tsupport (fun y => κ n (x-y)) ⊆ O :=
      shifted_support (hr n).2 hBuffer (hκ n).2.2.1 x hx
    have ht :=
      (SpatialWeakCurlDivKillsItsActualLaplacianTests.spatial_weak_curl_div_kills_its_actual_laplacian_tests
        O hO hCO u hWeak).2 (κ n) (hκ n).1 (hκK n) x hShift
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      have hi := (hConv n j).2 x i i
      have hj := (hConv n i).2 x j j
      have hz := ht.1 i j
      rw [integral_sub hi.1 hj.1] at hz
      rw [hi.2.2.1, hj.2.2.1]
      exact sub_eq_zero.mp hz
    · have hz := ht.2.1
      rw [integral_finsetSum Finset.univ (fun i _ => ((hConv n i).2 x i i).1)] at hz
      exact (Finset.sum_congr rfl (fun i _ => ((hConv n i).2 x i i).2.2.1)).trans hz
    · intro j
      have hz := ht.2.2 j
      simp only [Finset.mul_sum] at hz
      rw [integral_finsetSum Finset.univ (fun i _ => ((hConv n j).2 x i i).2.1)] at hz
      exact (Finset.sum_congr rfl (fun i _ => ((hConv n j).2 x i i).2.2.2)).trans hz
  have hURead (n : ℕ) (j : Fin 3) : (fun x => U n x j) = F n j := rfl
  have hUSmooth (n : ℕ) : ContDiff ℝ ∞ (U n) := by
    change ContDiff ℝ ∞ (fun x => (WithLp.toLp 2 (fun j : Fin 3 => F n j x) : Space))
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp
      (contDiff_pi.2 fun j => (hConv n j).1)
  refine ⟨hUSmooth, ?_, ?_⟩
  · intro n x hx
    simpa only [hURead] using hPhysical n x hx
  · have hScalarLimit (j : Fin 3) :
        ∃ (z : Lp ℝ 2 vol) (s : ℕ → Lp ℝ 2 vol),
          ⇑z =ᵐ[vol] O.indicator (fun y => coord j y) ∧
          (∀ n, ⇑(s n) =ᵐ[vol] F n j) ∧ Tendsto s atTop (𝓝 z) := by
      obtain ⟨z,s,hz,_,hs,_,_,hlim⟩ :=
        SpatialRestrictedLpHasItsActualMollifierLimit.the_same_spatial_restricted_lp_has_its_actual_mollifier_limit
          O hO hCO (coord j) r κ (fun n => (hr n).1) hrt (fun n => (hκ n).1)
            (fun n => (hκ n).2.1) (fun n => (hκ n).2.2.1) (fun n => (hκ n).2.2.2)
      refine ⟨z,s,hz,fun n => (hs n).trans (Eventually.of_forall fun x => ?_),hlim⟩
      apply integral_congr_ae
      exact (hCoord j).mono fun y hy => congrArg (fun t : ℝ => t * κ n (x-y)) hy
    choose z s hz hs hlim using hScalarLimit
    let νW := vol.restrict W
    let restrictA : Lp ℝ 2 vol →L[ℝ] Lp ℝ 2 νA := LpToLpRestrictCLM Space ℝ ℝ vol 2 A
    let restrictW : Lp ℝ 2 vol →L[ℝ] Lp ℝ 2 νW := LpToLpRestrictCLM Space ℝ ℝ vol 2 W
    let uA := rebuild νA (fun j => restrictA (z j))
    let sU (n : ℕ) := rebuild νA (fun j => restrictA (s j n))
    have hAO : A ⊆ O := hAW.trans hWO
    have hAν : νA ≤ ν := Measure.restrict_mono hAO le_rfl
    have hRA : νA ≤ vol := Measure.restrict_le_self
    have hRW : νW ≤ vol := Measure.restrict_le_self
    have hzA (j : Fin 3) : ⇑(restrictA (z j)) =ᵐ[νA] fun x => u x j := by
      refine (LpToLpRestrictCLM_coeFn ℝ A (z j)).trans ?_
      filter_upwards [(hz j).filter_mono (ae_mono hRA), (hCoord j).filter_mono (ae_mono hAν),
        ae_restrict_mem hA] with x he hc hx
      rw [he, indicator_of_mem (hAO hx), hc]
    have hsA (n : ℕ) (j : Fin 3) : ⇑(restrictA (s j n)) =ᵐ[νA] F n j :=
      (LpToLpRestrictCLM_coeFn ℝ A (s j n)).trans ((hs j n).filter_mono (ae_mono hRA))
    have hsW (n : ℕ) (j : Fin 3) : ⇑(restrictW (s j n)) =ᵐ[νW] F n j :=
      (LpToLpRestrictCLM_coeFn ℝ W (s j n)).trans ((hs j n).filter_mono (ae_mono hRW))
    have huA : ⇑uA =ᵐ[νA] ⇑u := by
      refine (rebuild_readback _).trans ?_
      filter_upwards [Filter.eventually_all.2 hzA] with x hx
      exact PiLp.ext (fun j => hx j)
    have hsU (n : ℕ) : ⇑(sU n) =ᵐ[νA] U n := by
      refine (rebuild_readback _).trans ?_
      filter_upwards [Filter.eventually_all.2 (hsA n)] with x hx
      exact PiLp.ext (fun j => (hx j).trans (congrFun (hURead n j).symm x))
    have hsULimit : Tendsto sU atTop (𝓝 uA) := by
      unfold sU uA rebuild
      apply tendsto_finsetSum Finset.univ
      intro j _
      exact (((liftAxis j).compLpL 2 νA).continuous.tendsto (restrictA (z j))).comp
        ((restrictA.continuous.tendsto (z j)).comp (hlim j))
    have hCW : IsCompact (closure W) :=
      hCO.of_isClosed_subset isClosed_closure (closure_mono hWO)
    let gradCut (x : Space) := ∑ i : Fin 3, (direction i χ x) ^ 2
    have hGradCont : Continuous gradCut := by
      unfold gradCut
      exact continuous_finsetSum Finset.univ (fun k _ => ((smooth_partial hχ k).continuous.pow 2))
    obtain ⟨B, hB⟩ := (hCW.image hGradCont).bddAbove
    let B₀ := max 0 B
    have hB₀ : 0 ≤ B₀ := le_max_left _ _
    have hBound (x : Space) (hx : x ∈ W) : gradCut x ≤ B₀ :=
      (hB (mem_image_of_mem _ (subset_closure hx))).trans (le_max_right _ _)
    have hMem (n : ℕ) (i j : Fin 3) : MemLp (direction i (F n j)) 2 νA :=
      memLp_on_local_set hCO hAO (smooth_partial (hConv n j).1 i).continuous
    let d (n : ℕ) (i j : Fin 3) := (hMem n i j).toLp (direction i (F n j))
    have hd (n : ℕ) (i j : Fin 3) : ⇑(d n i j) =ᵐ[νA] direction i (F n j) :=
      (hMem n i j).coeFn_toLp
    refine ⟨uA,sU,d,huA,hsU,hsULimit,?_,?_⟩
    · intro n i j
      simpa only [hURead] using hd n i j
    · intro i j
      have hValueCauchy : CauchySeq (fun m => restrictW (s j m)) :=
        ((restrictW.continuous.tendsto (z j)).comp (hlim j)).cauchySeq
      apply square_bound_preserves_cauchy (fun m => d m i j) (fun m => restrictW (s j m))
        (4 * B₀) (mul_nonneg (by norm_num) hB₀) hValueCauchy
      intro m n
      let v (x : Space) := F m j x - F n j x
      have hv : ContDiff ℝ ∞ v := (hConv m j).1.sub (hConv n j).1
      have hdSub (k : Fin 3) : direction k v = fun x => direction k (F m j) x - direction k (F n j) x :=
        direction_sub (hConv m j).1 (hConv n j).1 k
      have hLap (x : Space) (hx : x ∈ W) : (∑ k : Fin 3, direction k (direction k v) x) = 0 := by
        have hSecond (k : Fin 3) :
            direction k (direction k v) x = direction k (direction k (F m j)) x -
              direction k (direction k (F n j)) x := by
          rw [hdSub k, direction_sub (smooth_partial (hConv m j).1 k)
            (smooth_partial (hConv n j).1 k) k]
        rw [Finset.sum_congr rfl (fun k _ => hSecond k), Finset.sum_sub_distrib,
          (hPhysical m x hx).2.2 j, (hPhysical n x hx).2.2 j, sub_self]
      have hCaccioppoli :=
        (SpatialHarmonicValuesControlTheirActualInteriorGradient.the_spatial_harmonic_values_control_their_actual_interior_gradient
          W hW hCW v χ hv hχ hχK hχW hLap).2.2 A hA hχOne B₀ hB₀ hBound
      have hdDiff : ⇑(d m i j - d n i j) =ᵐ[νA] direction i v := by
        rw [hdSub i]
        filter_upwards [Lp.coeFn_sub (d m i j) (d n i j), hd m i j, hd n i j] with x hsub hm hn
        simpa only [Pi.sub_apply, hm, hn] using hsub
      have hvDiff : ⇑(restrictW (s j m) - restrictW (s j n)) =ᵐ[νW] v := by
        filter_upwards [Lp.coeFn_sub (restrictW (s j m)) (restrictW (s j n)), hsW m j, hsW n j]
          with x hsub hm hn
        simpa only [Pi.sub_apply, hm, hn, v] using hsub
      rw [norm_sq_from_readback _ hdDiff, norm_sq_from_readback _ hvDiff]
      have hInt (k : Fin 3) : Integrable (fun x => (direction k v x) ^ 2) νA :=
        (memLp_two_iff_sq_integrable (smooth_partial hv k).continuous.aestronglyMeasurable).1
          (memLp_on_local_set hCO hAO (smooth_partial hv k).continuous)
      calc
        (∫ x, (direction i v x) ^ 2 ∂νA) ≤ ∫ x, ∑ k : Fin 3, (direction k v x) ^ 2 ∂νA :=
          integral_mono (hInt i) (integrable_finsetSum Finset.univ (fun k _ => hInt k))
            (fun x => Finset.single_le_sum (fun k _ => sq_nonneg (direction k v x)) (Finset.mem_univ i))
        _ ≤ _ := hCaccioppoli


end KnotHolonomy.ProofExecution20261113.SpatialWeakAxisRowsHaveTheirActualMollifiedHarmonicLimits
