import KnotHolonomy.ProofExecution20261113.OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
import Mathlib.Analysis.Quaternion
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4 Ball μ D)

open OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation (weakSixDirection)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (the_actual_compact_overlap_has_its_common_supported_cutoff)

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCompactQuaternionTestHasSmoothFirstJetApproximants

open private dilRadius dilRadius_bounds tendsto_dilRadius from
  KnotHolonomy.ProofExecution20261113.OriginalCompactAdjointSobolevCoulombProduct
open private mollifyBall mollifyBall_derivative
  mollifyBall_scaled_uniform from
  KnotHolonomy.ProofExecution20261113.OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation

local notation "TestQ" => Quaternion ℝ

/- The test is already an ambient function.  At every point outside its
topological support it agrees with the zero map on a whole neighborhood. -/
private theorem one_global {U : Set E4} (hU : IsOpen U)
    {φ : E4 → TestQ} (hφ : ContDiffOn ℝ 1 φ U) (hs : tsupport φ ⊆ U) :
    ContDiff ℝ 1 φ := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ tsupport φ
  · exact hφ.contDiffAt (hU.mem_nhds (hs hx))
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hx)

private theorem continuous_direction {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E4 → V} (hf : ContDiff ℝ 1 f) (i : Fin 4) : Continuous (D f i) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

/- Restriction of volume to the ball changes neither of the two integrals.
For the term with differentiated scalar test we use support of its derivative. -/
private theorem first_weak_on_ball {φ : E4 → TestQ} (hφ : ContDiff ℝ 1 φ)
    (i : Fin 4) : weakSixDirection φ (D φ i) i := by
  intro ψ hψ hψc hψb
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hc : Continuous (D ψ i) := continuous_direction hψ₁ i
  have hd : Continuous (D φ i) := continuous_direction hφ i
  have hds : tsupport (D ψ i) ⊆ Ball :=
    (tsupport_fderiv_apply_subset ℝ _).trans hψb
  have hdc : HasCompactSupport (D ψ i) := hψc.fderiv_apply ℝ _
  have hright : Integrable (fun x => D ψ i x • φ x) volume :=
    (hc.smul hφ.continuous).integrable_of_hasCompactSupport hdc.smul_right
  have hleft : Integrable (fun x => ψ x • D φ i x) volume :=
    (hψ.continuous.smul hd).integrable_of_hasCompactSupport hψc.smul_right
  have hbase : Integrable (fun x => ψ x • φ x) volume :=
    (hψ.continuous.smul hφ.continuous).integrable_of_hasCompactSupport hψc.smul_right
  have hl : (∫ x, ψ x • D φ i x ∂μ) = ∫ x, ψ x • D φ i x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hψb h)), zero_smul]
  have hr : (∫ x, D ψ i x • φ x ∂μ) = ∫ x, D ψ i x • φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hds h)), zero_smul]
  rw [hl, hr]
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hright hleft hbase
    (fun x _ => hψ₁.differentiable (by simp) x)
    (fun x _ => hφ.differentiable (by simp) x)

private theorem compact_first_six {φ : E4 → TestQ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    MemLp φ 6 μ ∧ ∀ i, MemLp (D φ i) 6 μ ∧ weakSixDirection φ (D φ i) i := by
  have hv : MemLp φ 6 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  refine ⟨hv.restrict Ball, fun i => ?_⟩
  have hdc : HasCompactSupport (D φ i) := hc.fderiv_apply ℝ _
  have hd : MemLp (D φ i) 6 volume :=
    (continuous_direction hφ i).memLp_of_hasCompactSupport hdc
  exact ⟨hd.restrict Ball, first_weak_on_ball hφ i⟩

/- Supply just the first weak rows.  In particular no weak derivatives of
these rows are used in obtaining the smooth sequence. -/
private theorem first_mollifier_on_compact {φ : E4 → TestQ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    {K : Set E4} (hK : IsCompact K) (hKB : K ⊆ Ball) :
    ∃ H : ℕ → E4 → TestQ,
      (∀ n, ContDiff ℝ ∞ (H n) ∧ HasCompactSupport (H n)) ∧
      TendstoUniformlyOn H φ atTop K ∧
      ∀ i, TendstoUniformlyOn (fun n => D (H n) i) (D φ i) atTop K := by
  obtain ⟨hval, hrow⟩ := compact_first_six hφ hc
  let H := mollifyBall φ
  have hH := fun n => mollifyBall_derivative φ (D φ) hval hrow n
  have hdir (n : ℕ) (i : Fin 4) (x : E4) (hx : x ∈ K) :
      D (H n) i x = dilRadius n • mollifyBall (D φ i) n x :=
    (hH n).2.2 x (hKB hx) i
  have hval_lim : TendstoUniformlyOn H φ atTop K := by
    simpa only [H, one_smul] using
      (mollifyBall_scaled_uniform φ hval hφ.continuous.continuousOn
        (fun _ => 1) tendsto_const_nhds (fun _ => ⟨zero_le_one, le_rfl⟩) hK hKB).1
  have hrange (n : ℕ) : 0 ≤ dilRadius n ∧ dilRadius n ≤ 1 :=
    ⟨le_trans (by norm_num) (dilRadius_bounds n).1, (dilRadius_bounds n).2.1.le⟩
  refine ⟨H, fun n => ⟨(hH n).1, (hH n).2.1⟩, hval_lim, fun i => ?_⟩
  have hlim := (mollifyBall_scaled_uniform (D φ i) (hrow i).1
    (continuous_direction hφ i).continuousOn dilRadius tendsto_dilRadius hrange hK hKB).1
  exact hlim.congr (Eventually.of_forall fun n x hx => (hdir n i x hx).symm)

/- A continuous coefficient is bounded on K. The estimate below works
also when K is empty, since the denominator is always positive. -/
private theorem uniform_action {V : Type} [NormedAddCommGroup V]
    {K : Set E4} (hK : IsCompact K)
    {a : E4 → V} (ha : ContinuousOn a K)
    (P : V → TestQ → TestQ)
    (hP : ∀ c y z, ‖P c y - P c z‖ ≤ ‖c‖ * ‖y - z‖)
    {H : ℕ → E4 → TestQ} {φ : E4 → TestQ}
    (hH : TendstoUniformlyOn H φ atTop K) :
    TendstoUniformlyOn (fun n x => P (a x) (H n x))
      (fun x => P (a x) (φ x)) atTop K := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ha
  let M := max C 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hsmall := Metric.tendstoUniformlyOn_iff.mp hH (ε / M) (div_pos hε hM)
  filter_upwards [hsmall] with n hn x hx
  have hb : ‖a x‖ ≤ M := (hC x hx).trans (le_max_left C 1)
  have hd : ‖φ x - H n x‖ < ε / M := by
    simpa only [dist_eq_norm] using hn x hx
  rw [dist_eq_norm]
  calc
    ‖P (a x) (φ x) - P (a x) (H n x)‖
        ≤ ‖a x‖ * ‖φ x - H n x‖ := hP _ _ _
    _ ≤ M * ‖φ x - H n x‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ < ε := by rw [mul_comm]; exact (lt_div_iff₀ hM).mp hd

private theorem uniform_weight {K : Set E4} (hK : IsCompact K)
    {a : E4 → ℝ} (ha : ContinuousOn a K)
    {H : ℕ → E4 → TestQ} {φ : E4 → TestQ}
    (hH : TendstoUniformlyOn H φ atTop K) :
    TendstoUniformlyOn (fun n x => a x • H n x)
      (fun x => a x • φ x) atTop K := by
  refine uniform_action hK ha (fun c y => c • y) ?_ hH
  intro c y z
  rw [← smul_sub, norm_smul]

private theorem smul_direction {a : E4 → ℝ} {φ : E4 → TestQ}
    (ha : ContDiff ℝ 1 a) (hφ : ContDiff ℝ 1 φ) (i : Fin 4) (x : E4) :
    D (fun y => a y • φ y) i x =
      a x • D φ i x + D a i x • φ x := by
  unfold D
  rw [fderiv_fun_smul (ha.differentiable (by simp) x) (hφ.differentiable (by simp) x),
    add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply]

/- Both terms of the product rule have the same sequence index.
The scalar coefficient is allowed to vary on the compact set. -/
private theorem weighted_first_limit {K : Set E4} (hK : IsCompact K)
    {a : E4 → ℝ} (ha : ContDiff ℝ 1 a)
    {H : ℕ → E4 → TestQ} {φ : E4 → TestQ}
    (hH : ∀ n, ContDiff ℝ 1 (H n)) (hφ : ContDiff ℝ 1 φ)
    (hv : TendstoUniformlyOn H φ atTop K) (i : Fin 4)
    (hd : TendstoUniformlyOn (fun n => D (H n) i) (D φ i) atTop K) :
    TendstoUniformlyOn (fun n => D (fun y => a y • H n y) i)
      (D (fun y => a y • φ y) i) atTop K := by
  have hleft := uniform_weight hK ha.continuous.continuousOn hd
  have hright := uniform_weight hK (continuous_direction ha i).continuousOn hv
  have hadd : TendstoUniformlyOn
      (fun n x => a x • D (H n) i x + D a i x • H n x)
      (fun x => a x • D φ i x + D a i x • φ x) atTop K :=
    hleft.add hright
  have hprod : TendstoUniformlyOn
      (fun n => D (fun y => a y • H n y) i)
      (fun x => a x • D φ i x + D a i x • φ x) atTop K := by
    refine hadd.congr (Eventually.of_forall fun n x _ => ?_)
    exact (smul_direction ha (hH n) i x).symm
  exact hprod.congr_right (fun x _ => (smul_direction ha hφ i x).symm)

/- Choose K before mollification. On the support of φ the cutoff is one.
At all other points the identity follows directly from the zero value of φ. -/
private theorem supported_identity {U : Set E4} (hU : IsOpen U)
    {φ : E4 → TestQ} (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    ∃ χ : E4 → ℝ, ContDiff ℝ ∞ χ ∧ IsCompact (tsupport χ) ∧
      tsupport φ ⊆ tsupport χ ∧ tsupport χ ⊆ U ∧ (fun x => χ x • φ x) = φ := by
  obtain ⟨χ, W, _, hW, _, hχ, hχc, hχs, hone⟩ :=
    the_actual_compact_overlap_has_its_common_supported_cutoff (tsupport φ) U hc hU hs
  refine ⟨χ, hχ, hχc, ?_, hχs, ?_⟩
  · intro x hx
    apply subset_tsupport χ
    change χ x ≠ 0
    rw [hone x (hW hx)]
    exact one_ne_zero
  · funext x
    by_cases hx : x ∈ tsupport φ
    · rw [hone x (hW hx), one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]

private theorem keep_same_support_and_jet
    {χ : E4 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hK : IsCompact (tsupport χ))
    {φ : E4 → TestQ} (hφ : ContDiff ℝ 1 φ) (hid : (fun x => χ x • φ x) = φ)
    {H : ℕ → E4 → TestQ} (hH : ∀ n, ContDiff ℝ ∞ (H n))
    (hv : TendstoUniformlyOn H φ atTop (tsupport χ))
    (hd : ∀ i, TendstoUniformlyOn (fun n => D (H n) i) (D φ i) atTop (tsupport χ)) :
    ∃ F : ℕ → E4 → TestQ,
      (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧ tsupport (F n) ⊆ tsupport χ) ∧
      TendstoUniformlyOn F φ atTop (tsupport χ) ∧
      ∀ i, TendstoUniformlyOn (fun n => D (F n) i) (D φ i) atTop (tsupport χ) := by
  let F : ℕ → E4 → TestQ := fun n x => χ x • H n x
  have hs (n : ℕ) : tsupport (F n) ⊆ tsupport χ := tsupport_smul_subset_left χ (H n)
  have hc (n : ℕ) : HasCompactSupport (F n) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hs n)
  have he (n : ℕ) : ContDiff ℝ ∞ (F n) := hχ.smul (hH n)
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hH₁ (n : ℕ) : ContDiff ℝ 1 (H n) := (hH n).of_le (by simp)
  refine ⟨F, fun n => ⟨he n, hc n, hs n⟩, ?_, fun i => ?_⟩
  · have ht := uniform_weight hK hχ.continuous.continuousOn hv
    rw [hid] at ht
    exact ht
  · have ht := weighted_first_limit hK hχ₁ hH₁ hφ hv i (hd i)
    rw [hid] at ht
    exact ht

theorem one_compact_quaternion_test_has_smooth_first_jet_approximants :
    ∀ (U : Set (EuclideanSpace ℝ (Fin 4))), IsOpen U → U ⊆ Metric.ball (0 : (EuclideanSpace ℝ (Fin 4))) 1 →
    ∀ φ : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ), ContDiffOn ℝ 1 φ U → HasCompactSupport φ → tsupport φ ⊆ U →
    ∃ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K ∧ tsupport φ ⊆ K ∧ K ⊆ U ∧
    ∃ F : ℕ → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ),
    (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧ tsupport (F n) ⊆ K) ∧
    TendstoUniformlyOn F φ atTop K ∧
    let d := fun (i : Fin 4) (v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4))) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
    ∀ i : Fin 4, TendstoUniformlyOn (fun n => d i (F n)) (d i φ) atTop K := by
  intro U hU hUB φ hφ hc hs
  have hglobal := one_global hU hφ hs
  obtain ⟨χ, hχ, hK, hφK, hKU, hid⟩ := supported_identity hU hc hs
  have hKB : tsupport χ ⊆ Ball := hKU.trans hUB
  obtain ⟨H, hH, hv, hd⟩ := first_mollifier_on_compact hglobal hc hK hKB
  refine ⟨tsupport χ, hK, hφK, hKU, ?_⟩
  exact keep_same_support_and_jet hχ hK hglobal hid (fun n => (hH n).1) hv hd

private theorem checkedExpected :
  ∀ (U : Set (EuclideanSpace ℝ (Fin 4))), IsOpen U → U ⊆ Metric.ball (0 : (EuclideanSpace ℝ (Fin 4))) 1 →
    ∀ φ : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ), ContDiffOn ℝ 1 φ U → HasCompactSupport φ → tsupport φ ⊆ U →
    ∃ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K ∧ tsupport φ ⊆ K ∧ K ⊆ U ∧
    ∃ F : ℕ → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ),
    (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧ tsupport (F n) ⊆ K) ∧
    TendstoUniformlyOn F φ atTop K ∧
    let d := fun (i : Fin 4) (v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4))) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
    ∀ i : Fin 4, TendstoUniformlyOn (fun n => d i (F n)) (d i φ) atTop K := one_compact_quaternion_test_has_smooth_first_jet_approximants

end KnotHolonomy.ProofExecution20261113.OriginalOneCompactQuaternionTestHasSmoothFirstJetApproximants
