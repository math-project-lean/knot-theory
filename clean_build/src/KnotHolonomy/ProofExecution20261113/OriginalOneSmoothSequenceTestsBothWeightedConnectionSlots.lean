import KnotHolonomy.ProofExecution20261113.OriginalOneCompactQuaternionTestHasSmoothFirstJetApproximants
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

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
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4 D)

open OriginalOneCompactQuaternionTestHasSmoothFirstJetApproximants
  (one_compact_quaternion_test_has_smooth_first_jet_approximants)

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmoothSequenceTestsBothWeightedConnectionSlots

open private one_global continuous_direction uniform_action uniform_weight
  weighted_first_limit from
  KnotHolonomy.ProofExecution20261113.OriginalOneCompactQuaternionTestHasSmoothFirstJetApproximants

local notation "TestQ" => Quaternion ℝ

private def connection (A B : Fin 4 → E4 → TestQ) (j : Fin 4)
    (t : E4 → ℝ) (b : E4 → TestQ) (x : E4) : TestQ :=
  D (fun y => t y • b y) j x + B j x * (t x • b x) - (t x • b x) * A j x

private theorem connection_continuous {U : Set E4}
    {A B : Fin 4 → E4 → TestQ} {j : Fin 4}
    (hA : ContinuousOn (A j) U) (hB : ContinuousOn (B j) U)
    {t : E4 → ℝ} (ht : ContDiff ℝ 1 t) {b : E4 → TestQ} (hb : ContDiff ℝ 1 b) :
    ContinuousOn (connection A B j t b) U := by
  have hc : ContDiff ℝ 1 (fun x => t x • b x) := ht.smul hb
  have hd := (continuous_direction hc j).continuousOn (s := U)
  have hv := hc.continuous.continuousOn (s := U)
  exact (hd.add (hB.mul hv)).sub (hv.mul hA)

private theorem connection_zero {K : Set E4} (A B : Fin 4 → E4 → TestQ) (j : Fin 4)
    (t : E4 → ℝ) {b : E4 → TestQ} (hb : tsupport b ⊆ K) :
    ∀ x ∉ K, connection A B j t b x = 0 := by
  intro x hx
  have hsub : tsupport (fun y => t y • b y) ⊆ K :=
    (tsupport_smul_subset_right t b).trans hb
  have hdir : tsupport (D (fun y => t y • b y) j) ⊆ K :=
    (tsupport_fderiv_apply_subset ℝ _).trans hsub
  have hz : b x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hb h))
  have hd : D (fun y => t y • b y) j x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hdir h))
  unfold connection
  rw [hd, hz, smul_zero, mul_zero, zero_mul, zero_add, sub_zero]

/- Keep the order of the two quaternion products. The norm of the right
product uses commutation only in the real-valued bound. -/
private theorem connection_uniform {K : Set E4} (hK : IsCompact K)
    {A B : Fin 4 → E4 → TestQ} {j : Fin 4}
    (hA : ContinuousOn (A j) K) (hB : ContinuousOn (B j) K)
    {t : E4 → ℝ} (ht : ContDiff ℝ 1 t)
    {F : ℕ → E4 → TestQ} {φ : E4 → TestQ}
    (hF : ∀ n, ContDiff ℝ 1 (F n)) (hφ : ContDiff ℝ 1 φ)
    (hv : TendstoUniformlyOn F φ atTop K)
    (hd : TendstoUniformlyOn (fun n => D (F n) j) (D φ j) atTop K) :
    TendstoUniformlyOn (fun n => connection A B j t (F n))
      (connection A B j t φ) atTop K := by
  have hw := uniform_weight hK ht.continuous.continuousOn hv
  have hD := weighted_first_limit hK ht hF hφ hv j hd
  have hl := uniform_action hK hB (fun c y => c * y) (by
    intro c y z
    rw [← mul_sub]
    exact norm_mul_le _ _) hw
  have hr := uniform_action hK hA (fun c y => y * c) (by
    intro c y z
    rw [← sub_mul, mul_comm ‖c‖]
    exact norm_mul_le _ _) hw
  exact (hD.add hl).sub hr

private theorem pairing_bound {K : Set E4} {b : E4 → TestQ}
    (hzero : ∀ x ∉ K, b x = 0) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x ∈ K, ‖b x‖ ≤ M)
    (v : E4 → TestQ) (x : E4) : ‖⟪v x, b x⟫_ℝ‖ ≤ ‖v x‖ * M := by
  have hx : ‖b x‖ ≤ M := by
    by_cases h : x ∈ K
    · exact hb x h
    · rw [hzero x h, norm_zero]
      exact hM
  exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _))

private theorem pairing_integrable {U K : Set E4} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    {v : E4 → TestQ} (hv : Integrable v (volume.restrict U))
    {b : E4 → TestQ} (hb : ContinuousOn b U) (hz : ∀ x ∉ K, b x = 0) :
    Integrable (fun x => ⟪v x, b x⟫_ℝ) (volume.restrict U) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hb.mono hKU)
  have hm := hb.aestronglyMeasurable hU.measurableSet (μ := volume)
  refine (hv.norm.mul_const (max C 0)).mono' (hv.aestronglyMeasurable.inner hm) ?_
  exact Eventually.of_forall (pairing_bound hz (le_max_right C 0)
    (fun x hx => (hC x hx).trans (le_max_left C 0)) v)

/- An eventual bound is enough for the filter form of dominated convergence.
The finitely many earlier terms are integrable by the preceding estimate. -/
private theorem pairing_limit {U K : Set E4} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    {v : E4 → TestQ} (hv : Integrable v (volume.restrict U))
    {H : ℕ → E4 → TestQ} {b : E4 → TestQ}
    (hH : ∀ n, ContinuousOn (H n) U) (hb : ContinuousOn b U)
    (hHz : ∀ n x, x ∉ K → H n x = 0) (hbz : ∀ x ∉ K, b x = 0)
    (hlim : TendstoUniformlyOn H b atTop K) :
    Tendsto (fun n => ∫ x, ⟪v x, H n x⟫_ℝ ∂volume.restrict U)
      atTop (𝓝 (∫ x, ⟪v x, b x⟫_ℝ ∂volume.restrict U)) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hb.mono hKU)
  let M := max C 0 + 1
  have hM : 0 ≤ M := add_nonneg (le_max_right _ _) zero_le_one
  have hevent : ∀ᶠ n in atTop, ∀ x ∈ K, ‖H n x‖ ≤ M := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim 1 zero_lt_one] with n hn x hx
    have hd : ‖b x - H n x‖ < 1 := by simpa only [dist_eq_norm] using hn x hx
    exact (norm_le_norm_add_norm_sub (b x) (H n x)).trans
      (add_le_add ((hC x hx).trans (le_max_left C 0)) hd.le)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖v x‖ * M) ?_ ?_ (hv.norm.mul_const M) ?_
  · exact Eventually.of_forall fun n => hv.aestronglyMeasurable.inner
      ((hH n).aestronglyMeasurable hU.measurableSet)
  · filter_upwards [hevent] with n hn
    exact Eventually.of_forall (pairing_bound (hHz n) hM hn v)
  · refine Eventually.of_forall fun x => ?_
    have hxlim : Tendsto (fun n => H n x) atTop (𝓝 (b x)) := by
      by_cases hx : x ∈ K
      · exact hlim.tendsto_at hx
      · simp only [fun n => hHz n x hx, hbz x hx]
        exact tendsto_const_nhds
    exact tendsto_const_nhds.inner hxlim

private theorem weighted_pairing {U K : Set E4} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    {v : E4 → TestQ} (hv : Integrable v (volume.restrict U))
    {g : E4 → ℝ} (hg : ContinuousOn g U)
    {H : ℕ → E4 → TestQ} {b : E4 → TestQ}
    (hH : ∀ n, ContinuousOn (H n) U) (hb : ContinuousOn b U)
    (hHz : ∀ n x, x ∉ K → H n x = 0) (hbz : ∀ x ∉ K, b x = 0)
    (hlim : TendstoUniformlyOn H b atTop K) :
    Integrable (fun x => g x * ⟪v x, b x⟫_ℝ) (volume.restrict U) ∧
    (∀ n, Integrable (fun x => g x * ⟪v x, H n x⟫_ℝ) (volume.restrict U)) ∧
    Tendsto (fun n => ∫ x, g x * ⟪v x, H n x⟫_ℝ ∂volume.restrict U)
      atTop (𝓝 (∫ x, g x * ⟪v x, b x⟫_ℝ ∂volume.restrict U)) := by
  have hGc (n : ℕ) : ContinuousOn (fun x => g x • H n x) U := hg.smul (hH n)
  have hgc : ContinuousOn (fun x => g x • b x) U := hg.smul hb
  have hGz (n : ℕ) (x : E4) (hx : x ∉ K) : g x • H n x = 0 := by
    rw [hHz n x hx, smul_zero]
  have hgz (x : E4) (hx : x ∉ K) : g x • b x = 0 := by
    rw [hbz x hx, smul_zero]
  have hscaled := uniform_weight hK (hg.mono hKU) hlim
  refine ⟨?_, fun n => ?_, ?_⟩
  · simpa only [real_inner_smul_right] using
      pairing_integrable hU hK hKU hv hgc hgz
  · simpa only [real_inner_smul_right] using
      pairing_integrable hU hK hKU hv (hGc n) (hGz n)
  · simpa only [real_inner_smul_right] using
      pairing_limit hU hK hKU hv hGc hgc hGz hgz hscaled

theorem one_smooth_sequence_tests_both_weighted_connection_slots :
    ∀ (U : Set (EuclideanSpace ℝ (Fin 4))), IsOpen U → U ⊆ Metric.ball (0 : (EuclideanSpace ℝ (Fin 4))) 1 →
    ∀ φ : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ), ContDiffOn ℝ 1 φ U → HasCompactSupport φ → tsupport φ ⊆ U →
    ∃ F : ℕ → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ),
    (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧ tsupport (F n) ⊆ U) ∧
    ∀ A B : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ), (∀ i, ContinuousOn (A i) U) → (∀ i, ContinuousOn (B i) U) →
    ∀ v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ), MemLp v 2 (volume.restrict U) →
    ∀ g t : (EuclideanSpace ℝ (Fin 4)) → ℝ, ContinuousOn g U → ContDiff ℝ ∞ t → ∀ j : Fin 4,
    let ν := volume.restrict U
    let d := fun (i : Fin 4) (v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4))) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
    let D := fun (A' B' : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) i (b : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) x =>
      d i b x + B' i x * b x - b x * A' i x
    let L := fun (b : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4))) => g x * ⟪v x, b x⟫_ℝ
    let T := fun (b : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) => D A B j (fun x => t x • b x)
    (Integrable (L φ) ν ∧ Integrable (L (T φ)) ν) ∧
    (∀ n, Integrable (L (F n)) ν ∧ Integrable (L (T (F n))) ν) ∧
    Tendsto (fun n => ∫ x, L (F n) x ∂ν) atTop (𝓝 (∫ x, L φ x ∂ν)) ∧
    Tendsto (fun n => ∫ x, L (T (F n)) x ∂ν) atTop (𝓝 (∫ x, L (T φ) x ∂ν)) := by
  intro U hU hUB φ hφ hc hs
  obtain ⟨K, hK, hφK, hKU, F, hF, hval, hdir⟩ :=
    one_compact_quaternion_test_has_smooth_first_jet_approximants U hU hUB φ hφ hc hs
  have hφ₁ : ContDiff ℝ 1 φ := one_global hU hφ hs
  have hF₁ (n : ℕ) : ContDiff ℝ 1 (F n) := (hF n).1.of_le (by simp)
  refine ⟨F, fun n => ⟨(hF n).1, (hF n).2.1, (hF n).2.2.trans hKU⟩, ?_⟩
  intro A B hA hB v hv g t hg ht j
  let : IsFiniteMeasure (volume.restrict U) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono hUB) measure_ball_lt_top
  have hv₁ : Integrable v (volume.restrict U) := hv.integrable (by norm_num)
  have hFz (n : ℕ) (x : E4) (hx : x ∉ K) : F n x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx ((hF n).2.2 h))
  have hφz (x : E4) (hx : x ∉ K) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hφK h))
  have hplain := weighted_pairing hU hK hKU hv₁ hg
    (fun n => (hF₁ n).continuous.continuousOn) hφ₁.continuous.continuousOn hFz hφz hval
  have ht₁ : ContDiff ℝ 1 t := ht.of_le (by simp)
  have hj : TendstoUniformlyOn (fun n => D (F n) j) (D φ j) atTop K := hdir j
  have hconv := connection_uniform (A := A) (B := B) (j := j) hK
    ((hA j).mono hKU) ((hB j).mono hKU) ht₁ hF₁ hφ₁ hval hj
  have hconn := weighted_pairing hU hK hKU hv₁ hg
    (fun n => connection_continuous (A := A) (B := B) (j := j) (hA j) (hB j) ht₁ (hF₁ n))
    (connection_continuous (A := A) (B := B) (j := j) (hA j) (hB j) ht₁ hφ₁)
    (fun n => connection_zero A B j t (hF n).2.2) (connection_zero A B j t hφK) hconv
  exact ⟨⟨hplain.1, hconn.1⟩, fun n => ⟨hplain.2.1 n, hconn.2.1 n⟩,
    hplain.2.2, hconn.2.2⟩

private theorem checkedExpected :
  ∀ (U : Set (EuclideanSpace ℝ (Fin 4))), IsOpen U → U ⊆ Metric.ball (0 : (EuclideanSpace ℝ (Fin 4))) 1 →
    ∀ φ : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ), ContDiffOn ℝ 1 φ U → HasCompactSupport φ → tsupport φ ⊆ U →
    ∃ F : ℕ → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ),
    (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧ tsupport (F n) ⊆ U) ∧
    ∀ A B : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ), (∀ i, ContinuousOn (A i) U) → (∀ i, ContinuousOn (B i) U) →
    ∀ v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ), MemLp v 2 (volume.restrict U) →
    ∀ g t : (EuclideanSpace ℝ (Fin 4)) → ℝ, ContinuousOn g U → ContDiff ℝ ∞ t → ∀ j : Fin 4,
    let ν := volume.restrict U
    let d := fun (i : Fin 4) (v : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4))) =>
      fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))
    let D := fun (A' B' : Fin 4 → (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) i (b : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) x =>
      d i b x + B' i x * b x - b x * A' i x
    let L := fun (b : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) (x : (EuclideanSpace ℝ (Fin 4))) => g x * ⟪v x, b x⟫_ℝ
    let T := fun (b : (EuclideanSpace ℝ (Fin 4)) → (Quaternion ℝ)) => D A B j (fun x => t x • b x)
    (Integrable (L φ) ν ∧ Integrable (L (T φ)) ν) ∧
    (∀ n, Integrable (L (F n)) ν ∧ Integrable (L (T (F n))) ν) ∧
    Tendsto (fun n => ∫ x, L (F n) x ∂ν) atTop (𝓝 (∫ x, L φ x ∂ν)) ∧
    Tendsto (fun n => ∫ x, L (T (F n)) x ∂ν) atTop (𝓝 (∫ x, L (T φ) x ∂ν)) := one_smooth_sequence_tests_both_weighted_connection_slots

end KnotHolonomy.ProofExecution20261113.OriginalOneSmoothSequenceTestsBothWeightedConnectionSlots
