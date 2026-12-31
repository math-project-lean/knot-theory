import KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 22000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSupportedProjectionBlocksKeepTheirActualSmoothJets

universe u
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (D)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (strongSixOnWindow)

def ExpectedActualSupportedScalarKeepsItsSameStrongSixValues : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W K : Set E4) (w : E4 → ℝ) (C : ℝ) (f : ℕ → E4 → E) (a : E4 → E),
    MeasurableSet W → MeasurableSet K → Continuous w → 0 ≤ C →
    (∀ x ∈ W, ‖w x‖ ≤ C) → (∀ x ∈ W, x ∉ K → w x = 0) →
    strongSixOnWindow K f a →
    strongSixOnWindow W (fun n x => w x • f n x) (fun x => w x • a x)

def ExpectedActualSupportedWeightKeepsItsSameOrderedSmoothApproximation : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K W : Set E4) (w : E4 → ℝ)
    (f : ℕ → E4 → E) (a : E4 → E) (Da : Fin 4 → E4 → E)
    (Ja : Fin 4 → Fin 4 → E4 → E),
    let Ks := K ∩ tsupport w
    let F := fun n x => w x • f n x
    let A := fun x => w x • a x
    let B := fun k x => D w k x • a x + w x • Da k x
    let Q := fun l k x => D (D w k) l x • a x + D w k x • Da l x +
      D w l x • Da k x + w x • Ja l k x
    IsCompact K → MeasurableSet W → W ⊆ K →
    ContDiff ℝ ∞ w → HasCompactSupport w →
    (∀ l, tsupport (D w l) ⊆ tsupport w) →
    (∀ l k, tsupport (D (D w k) l) ⊆ tsupport w) →
    (∀ n, ContDiff ℝ ∞ (f n)) →
    TendstoUniformlyOn f a atTop Ks →
    (∀ k, TendstoUniformlyOn (fun n => D (f n) k) (Da k) atTop Ks) →
    strongSixOnWindow Ks f a →
    (∀ k, strongSixOnWindow Ks (fun n => D (f n) k) (Da k)) →
    (∀ l k, strongSixOnWindow Ks (fun n => D (D (f n) k) l) (Ja l k)) →
    (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n)) ∧
    ContinuousOn A K ∧ (∀ k, ContinuousOn (B k) K) ∧
    TendstoUniformlyOn F A atTop K ∧
    (∀ k, TendstoUniformlyOn (fun n => D (F n) k) (B k) atTop K) ∧
    strongSixOnWindow W F A ∧
    (∀ k, strongSixOnWindow W (fun n => D (F n) k) (B k)) ∧
    (∀ l k, strongSixOnWindow W (fun n => D (D (F n) k) l) (Q l k)) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n x, x ∈ K →
      ‖F n x‖ ≤ M ∧ ‖A x‖ ≤ M ∧ ∀ k, ‖D (F n) k x‖ ≤ M ∧ ‖B k x‖ ≤ M


variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem the_same_actual_supported_scalar_keeps_its_strong_six_values :
    ExpectedActualSupportedScalarKeepsItsSameStrongSixValues.{u} := by
  intro E _ _ W K w C f a hW hK hw _hC hBound hZero hStrong
  let U := K ∩ W
  let ν : Measure E4 := volume.restrict W
  let μ : Measure E4 := volume.restrict U
  have hU : MeasurableSet U := hK.inter hW
  have hRestr : ν.restrict U = μ := by
    rw [Measure.restrict_restrict hU]
    exact congrArg (fun s : Set E4 => (volume : Measure E4).restrict s)
      (inter_eq_left.mpr (inter_subset_right : U ⊆ W))
  have hLe : μ ≤ (volume : Measure E4).restrict K :=
    Measure.restrict_mono inter_subset_left le_rfl
  have hSize (g : E4 → E) : ∀ᵐ x ∂μ, ‖w x • g x‖ ≤ C * ‖g x‖ :=
    ae_restrict_of_forall_mem hU fun x hx => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hBound x hx.2) (norm_nonneg _)
  have hProd (g : E4 → E) (hg : MemLp g 6 μ) : MemLp (fun x => w x • g x) 6 μ :=
    hg.of_le_mul (hw.aestronglyMeasurable.smul hg.aestronglyMeasurable) (hSize g)
  have hIndicator (g : E4 → E) :
      U.indicator (fun x => w x • g x) =ᵐ[ν] fun x => w x • g x :=
    ae_restrict_of_forall_mem hW fun x hx => by
      by_cases hxK : x ∈ K
      · exact Set.indicator_of_mem (show x ∈ U from ⟨hxK, hx⟩) _
      · rw [Set.indicator_of_notMem (show x ∉ U from fun hu => hxK hu.1)]
        change 0 = w x • g x
        rw [hZero x hx hxK, zero_smul]
  have hExtend (g : E4 → E) (hg : MemLp g 6 μ) : MemLp (fun x => w x • g x) 6 ν := by
    apply (memLp_congr_ae (hIndicator g)).mp
    rw [memLp_indicator_iff_restrict hU, hRestr]
    exact hProd g hg
  refine ⟨fun n => hExtend _ ((hStrong.1 n).mono_measure hLe),
    hExtend _ (hStrong.2.1.mono_measure hLe), ?_⟩
  have hTend :
      Tendsto (fun n => ENNReal.ofReal C *
        eLpNorm (fun x => f n x - a x) 6 (volume.restrict K)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul hStrong.2.2 (Or.inr ENNReal.ofReal_ne_top :
        (0 : ℝ≥0∞) ≠ 0 ∨ ENNReal.ofReal C ≠ (∞ : ℝ≥0∞))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTend
    (fun _ => zero_le) ?_
  intro n
  let g := fun x => f n x - a x
  have hg : MemLp g 6 μ := ((hStrong.1 n).sub hStrong.2.1).mono_measure hLe
  calc
    eLpNorm (fun x => w x • f n x - w x • a x) 6 ν =
        eLpNorm (fun x => w x • g x) 6 ν := by simp only [g, smul_sub]
    _ = eLpNorm (U.indicator (fun x => w x • g x)) 6 ν :=
      (eLpNorm_congr_ae (hIndicator g)).symm
    _ = eLpNorm (fun x => w x • g x) 6 μ := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hU, hRestr]
    _ ≤ ENNReal.ofReal C * eLpNorm g 6 μ :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hProd g hg).aestronglyMeasurable (hSize g) 6
    _ ≤ ENNReal.ofReal C * eLpNorm g 6 (volume.restrict K) :=
      mul_le_mul' le_rfl (eLpNorm_mono_measure _ hLe)

omit [NormedSpace ℝ E] in
private theorem strong_six_add {W : Set E4} {f g : ℕ → E4 → E} {a b : E4 → E}
    (hf : strongSixOnWindow W f a) (hg : strongSixOnWindow W g b) :
    strongSixOnWindow W (fun n x => f n x + g n x) (fun x => a x + b x) := by
  let ν : Measure E4 := volume.restrict W
  refine ⟨fun n => (hf.1 n).add (hg.1 n), hf.2.1.add hg.2.1, ?_⟩
  have hSum : Tendsto (fun n => eLpNorm (fun x => f n x - a x) 6 ν +
      eLpNorm (fun x => g n x - b x) 6 ν) atTop (𝓝 0) := by
    simpa only [zero_add] using hf.2.2.add hg.2.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
    (fun _ => zero_le) ?_
  intro n
  have hDiff : (fun x => f n x + g n x - (a x + b x)) =
      (fun x => f n x - a x) + (fun x => g n x - b x) := by
    funext x
    exact add_sub_add_comm _ _ _ _
  change eLpNorm (fun x => f n x + g n x - (a x + b x)) 6 ν ≤ _
  rw [hDiff]
  exact eLpNorm_add_le (by norm_num)

omit [NormedSpace ℝ E] in
private theorem uniform_add {K : Set E4} {f g : ℕ → E4 → E} {a b : E4 → E}
    (hf : TendstoUniformlyOn f a atTop K) (hg : TendstoUniformlyOn g b atTop K) :
    TendstoUniformlyOn (fun n x => f n x + g n x) (fun x => a x + b x) atTop K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf (ε / 2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp hg (ε / 2) (half_pos hε)] with n hfn hgn
  intro x hx
  have hfa := hfn x hx
  have hgb := hgn x hx
  simp only [dist_eq_norm] at hfa hgb ⊢
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans_lt (by linarith)

private theorem supported_uniform_smul {K S : Set E4} {w : E4 → ℝ}
    {f : ℕ → E4 → E} {a : E4 → E} {C : ℝ} (hC : 0 < C)
    (hBound : ∀ x ∈ K, ‖w x‖ ≤ C) (hZero : ∀ x ∈ K, x ∉ S → w x = 0)
    (h : TendstoUniformlyOn f a atTop S) :
    TendstoUniformlyOn (fun n x => w x • f n x) (fun x => w x • a x) atTop K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε / C) (div_pos hε hC)] with n hn
  intro x hx
  by_cases hxS : x ∈ S
  · have hSmall := hn x hxS
    rw [dist_eq_norm] at hSmall ⊢
    rw [← smul_sub, norm_smul]
    calc
      _ ≤ C * ‖a x - f n x‖ := mul_le_mul_of_nonneg_right (hBound x hx) (norm_nonneg _)
      _ < ε := by rw [mul_comm]; exact (lt_div_iff₀ hC).mp hSmall
  · simpa only [hZero x hx hxS, zero_smul, dist_self] using hε

omit [NormedSpace ℝ E] in
private theorem uniform_limit_and_global_bound {K : Set E4} {f : ℕ → E4 → E} {a : E4 → E}
    (hK : IsCompact K) (hf : ∀ n, ContinuousOn (f n) K)
    (h : TendstoUniformlyOn f a atTop K) :
    ContinuousOn a K ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ n x, x ∈ K → ‖f n x‖ ≤ M ∧ ‖a x‖ ≤ M := by
  have ha := h.continuousOn <| (Filter.Eventually.of_forall hf).frequently
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn ha
  have hb (n : ℕ) : ∃ C : ℝ, ∀ x ∈ K, ‖f n x‖ ≤ C :=
    hK.exists_bound_of_continuousOn (hf n)
  choose C hC using hb
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one)
  let M := max 0 A + 1 + ∑ n ∈ Finset.range N, max 0 (C n)
  have hSum : 0 ≤ ∑ n ∈ Finset.range N, max 0 (C n) :=
    Finset.sum_nonneg fun n _ => le_max_left 0 (C n)
  have hA_M : A + 1 ≤ M := by
    dsimp only [M]
    linarith [le_max_right 0 A]
  refine ⟨ha, M, by dsimp only [M]; linarith [le_max_left 0 A], ?_⟩
  intro n x hx
  refine ⟨?_, (hA x hx).trans (by linarith)⟩
  by_cases hn : n < N
  · have hInit : max 0 (C n) ≤ ∑ m ∈ Finset.range N, max 0 (C m) :=
      Finset.single_le_sum (fun m _ => le_max_left 0 (C m)) (Finset.mem_range.mpr hn)
    exact (hC n x hx).trans <| (le_max_right 0 (C n)).trans <| hInit.trans (by
      dsimp only [M]
      linarith [le_max_left 0 A])
  · have hClose := hN n (Nat.le_of_not_gt hn) x hx
    rw [dist_comm, dist_eq_norm] at hClose
    calc
      ‖f n x‖ = ‖(f n x - a x) + a x‖ := by rw [sub_add_cancel]
      _ ≤ ‖f n x - a x‖ + ‖a x‖ := norm_add_le _ _
      _ ≤ A + 1 := by linarith [hA x hx]
      _ ≤ M := hA_M

private theorem smooth_direction {g : E4 → E} (hg : ContDiff ℝ ∞ g) (i : Fin 4) :
    ContDiff ℝ ∞ (D g i) :=
  (hg.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem direction_smul {w : E4 → ℝ} {g : E4 → E} (hw : ContDiff ℝ ∞ w)
    (hg : ContDiff ℝ ∞ g) (i : Fin 4) :
    D (fun x => w x • g x) i = fun x => D w i x • g x + w x • D g i x := by
  funext x
  have hwx := (hw.differentiable (by simp) x).hasFDerivAt
  have hgx := (hg.differentiable (by simp) x).hasFDerivAt
  have hprod : HasFDerivAt (fun x => w x • g x) _ x := hwx.smul hgx
  rw [D, hprod.fderiv, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, add_comm]

private theorem direction_add {g h : E4 → E} (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (i : Fin 4) :
    D (fun x => g x + h x) i = fun x => D g i x + D h i x := by
  funext x
  have hgx := (hg.differentiable (by simp) x).hasFDerivAt
  have hhx := (hh.differentiable (by simp) x).hasFDerivAt
  have hadd : HasFDerivAt (fun x => g x + h x) _ x := hgx.add hhx
  rw [D, hadd.fderiv, add_apply]

private theorem ordered_direction_smul {w : E4 → ℝ} {g : E4 → E}
    (hw : ContDiff ℝ ∞ w) (hg : ContDiff ℝ ∞ g) (l k : Fin 4) :
    D (D (fun x => w x • g x) k) l = fun x => D (D w k) l x • g x +
      D w k x • D g l x + D w l x • D g k x + w x • D (D g k) l x := by
  have hLeft : ContDiff ℝ ∞ (fun x => D w k x • g x) :=
    (smooth_direction hw k).smul hg
  have hRight : ContDiff ℝ ∞ (fun x => w x • D g k x) :=
    hw.smul (smooth_direction hg k)
  rw [direction_smul hw hg k, direction_add hLeft hRight l,
    direction_smul (smooth_direction hw k) hg l,
    direction_smul hw (smooth_direction hg k) l]
  simp only [add_assoc]

private theorem support_vanishes {K : Set E4} {w c : E4 → ℝ}
    (hc : tsupport c ⊆ tsupport w) :
    ∀ x ∈ K, x ∉ K ∩ tsupport w → c x = 0 :=
  fun _x hx hxS => image_eq_zero_of_notMem_tsupport fun h => hxS ⟨hx, hc h⟩

theorem the_same_actual_supported_weight_keeps_its_ordered_smooth_approximation :
    ExpectedActualSupportedWeightKeepsItsSameOrderedSmoothApproximation.{u} := by
  intro E _ _ K W w f a Da Ja
  dsimp only
  intro hK hW hWK hw hwc hDW hDDW hf hUnif hUnifD hSix hSixD hSixDD
  let Ks := K ∩ tsupport w
  let F := fun n x => w x • f n x
  let A := fun x => w x • a x
  let B := fun k x => D w k x • a x + w x • Da k x
  let Q := fun l k x => D (D w k) l x • a x + D w k x • Da l x +
    D w l x • Da k x + w x • Ja l k x
  have hKs : MeasurableSet Ks := hK.measurableSet.inter isClosed_closure.measurableSet
  have hSmooth (n : ℕ) : ContDiff ℝ ∞ (F n) := hw.smul (hf n)
  have hFirst (n : ℕ) (k : Fin 4) :
      D (F n) k = fun x => D w k x • f n x + w x • D (f n) k x :=
    direction_smul hw (hf n) k
  have hSecond (n : ℕ) (l k : Fin 4) :
      D (D (F n) k) l = fun x => D (D w k) l x • f n x + D w k x • D (f n) l x +
        D w l x • D (f n) k x + w x • D (D (f n) k) l x :=
    ordered_direction_smul hw (hf n) l k
  have hWeightedUnif (c : E4 → ℝ) (hc : Continuous c) (hcS : tsupport c ⊆ tsupport w)
      {g : ℕ → E4 → E} {b : E4 → E} (hg : TendstoUniformlyOn g b atTop Ks) :
      TendstoUniformlyOn (fun n x => c x • g n x) (fun x => c x • b x) atTop K := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
    exact supported_uniform_smul (lt_of_lt_of_le zero_lt_one (le_max_left 1 C))
      (fun x hx => (hC x hx).trans (le_max_right 1 C)) (support_vanishes hcS) hg
  have hWeightedSix (c : E4 → ℝ) (hc : Continuous c) (hcS : tsupport c ⊆ tsupport w)
      {g : ℕ → E4 → E} {b : E4 → E} (hg : strongSixOnWindow Ks g b) :
      strongSixOnWindow W (fun n x => c x • g n x) (fun x => c x • b x) := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
    exact the_same_actual_supported_scalar_keeps_its_strong_six_values
      E W Ks c (max 0 C) g b hW hKs hc (le_max_left 0 C)
      (fun x hx => (hC x (hWK hx)).trans (le_max_right 0 C))
      (fun x hx => support_vanishes hcS x (hWK hx)) hg
  have hDU (i : Fin 4) : Continuous (D w i) := (smooth_direction hw i).continuous
  have hDDU (l k : Fin 4) : Continuous (D (D w k) l) :=
    (smooth_direction (smooth_direction hw k) l).continuous
  have hUF : TendstoUniformlyOn F A atTop K :=
    hWeightedUnif w hw.continuous Subset.rfl hUnif
  have hUB (k : Fin 4) : TendstoUniformlyOn (fun n => D (F n) k) (B k) atTop K := by
    simpa only [hFirst, B] using
      uniform_add (hWeightedUnif _ (hDU k) (hDW k) hUnif)
        (hWeightedUnif w hw.continuous Subset.rfl (hUnifD k))
  have hSF : strongSixOnWindow W F A := hWeightedSix w hw.continuous Subset.rfl hSix
  have hSB (k : Fin 4) : strongSixOnWindow W (fun n => D (F n) k) (B k) := by
    simpa only [hFirst, B] using
      strong_six_add (hWeightedSix _ (hDU k) (hDW k) hSix)
        (hWeightedSix w hw.continuous Subset.rfl (hSixD k))
  have hSQ (l k : Fin 4) : strongSixOnWindow W (fun n => D (D (F n) k) l) (Q l k) := by
    simpa only [hSecond, Q] using
      strong_six_add
        (strong_six_add
          (strong_six_add (hWeightedSix _ (hDDU l k) (hDDW l k) hSix)
            (hWeightedSix _ (hDU k) (hDW k) (hSixD l)))
          (hWeightedSix _ (hDU l) (hDW l) (hSixD k)))
        (hWeightedSix w hw.continuous Subset.rfl (hSixDD l k))
  obtain ⟨hAC, M, hM, hFBound⟩ :=
    uniform_limit_and_global_bound hK (fun n => (hSmooth n).continuous.continuousOn) hUF
  have hBCB (k : Fin 4) :=
    uniform_limit_and_global_bound hK
      (fun n => (smooth_direction (hSmooth n) k).continuous.continuousOn) (hUB k)
  choose bound hBound hBnd using fun k => (hBCB k).2
  let S := ∑ k : Fin 4, bound k
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => hBound k
  have hkS (k : Fin 4) : bound k ≤ S :=
    Finset.single_le_sum (fun j _ => hBound j) (Finset.mem_univ k)
  refine ⟨fun n => ⟨hSmooth n, hwc.smul_right⟩, hAC, fun k => (hBCB k).1,
    hUF, hUB, hSF, hSB, hSQ, M + S, add_nonneg hM hS, ?_⟩
  intro n x hx
  have hMS : M ≤ M + S := le_add_of_nonneg_right hS
  refine ⟨(hFBound n x hx).1.trans hMS, (hFBound n x hx).2.trans hMS, ?_⟩
  intro k
  have hkMS : bound k ≤ M + S := (hkS k).trans (le_add_of_nonneg_left hM)
  exact ⟨(hBnd k n x hx).1.trans hkMS, (hBnd k n x hx).2.trans hkMS⟩

end KnotHolonomy.ProofExecution20261113.OriginalSupportedProjectionBlocksKeepTheirActualSmoothJets
