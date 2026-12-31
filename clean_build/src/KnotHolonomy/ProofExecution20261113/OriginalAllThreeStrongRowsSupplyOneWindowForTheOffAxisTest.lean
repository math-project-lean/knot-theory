import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
import Mathlib.Analysis.Quaternion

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

namespace KnotHolonomy.ProofExecution20261113.OriginalAllThreeStrongRowsSupplyOneWindowForTheOffAxisTest

open private readScalar encode decode from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts

/-- One scalar coefficient is read from the original colour sequence. The bound
is simultaneous in n, as is the neighbourhood on which continuity holds. -/
private theorem coordinateControl {ι : Type} (b : Module.Basis ι ℝ (Quaternion ℝ))
    (i : ι) {x : E4} {f : ℕ → E4 → Quaternion ℝ} (hf : StrongReadAt 3 x f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ z in 𝓝 x, ∀ n,
      ContinuousAt (fun y => b.repr (f n y) i) z ∧ ‖b.repr (f n z) i‖ ≤ K := by
  obtain ⟨r, hr, _, hc, ⟨M, hM, hb⟩, _⟩ := hf (encode b i)
  refine ⟨‖readScalar‖ * M, mul_nonneg (norm_nonneg _) hM, ?_⟩
  filter_upwards [Metric.ball_mem_nhds x hr] with z hz
  intro n
  have he : (fun y => b.repr (f n y) i) =
      (fun y => readScalar (encode b i (f n y))) :=
    funext fun y => (decode b i (f n y)).symm
  constructor
  · rw [he]
    exact readScalar.continuous.continuousAt.comp
      ((hc n).continuousAt (Metric.isOpen_ball.mem_nhds hz))
  · rw [← decode b i (f n z)]
    exact (readScalar.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hb n z hz) (norm_nonneg _))

/-- Decode before taking the norm so the estimate controls the actual value,
independently of any choice of measurable representatives for the weak jets. -/
private theorem assembleCoordinates {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℝ (Quaternion ℝ)) (K : ι → ℝ)
    (g : E4 → Quaternion ℝ) (z : E4)
    (h : ∀ i, ContinuousAt (fun y => b.repr (g y) i) z ∧ ‖b.repr (g z) i‖ ≤ K i) :
    ContinuousAt g z ∧ ‖g z‖ ≤ ∑ i, K i * ‖b i‖ := by
  have he : g = (fun y => ∑ i, b.repr (g y) i • b i) :=
    funext fun y => (b.sum_repr (g y)).symm
  constructor
  · rw [he]
    exact tendsto_finsetSum Finset.univ fun i _ =>
      ((h i).1.smul (continuousAt_const (y := b i))).tendsto
  · calc
      ‖g z‖ = ‖∑ i, b.repr (g z) i • b i‖ := by rw [b.sum_repr]
      _ ≤ ∑ i, ‖b.repr (g z) i • b i‖ := norm_sum_le _ _
      _ ≤ ∑ i, K i * ‖b i‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (h i).2 (norm_nonneg _)

private theorem quaternionControl {x : E4} {f : ℕ → E4 → Quaternion ℝ}
    (hf : StrongReadAt 3 x f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ z in 𝓝 x, ∀ n,
      ContinuousAt (f n) z ∧ ‖f n z‖ ≤ K := by
  let b := Module.finBasis ℝ (Quaternion ℝ)
  choose K hK hk using fun i => coordinateControl b i hf
  refine ⟨∑ i, K i * ‖b i‖,
    Finset.sum_nonneg (fun i _ => mul_nonneg (hK i) (norm_nonneg _)), ?_⟩
  filter_upwards [Filter.eventually_all.mpr hk] with z hz
  exact fun n => assembleCoordinates b K (f n) z fun i => hz i n

private theorem rowControl {x : E4} {A : Fin 4 → ℕ → E4 → Quaternion ℝ}
    (hA : ∀ i, StrongReadAt 3 x (A i)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ z in 𝓝 x, ∀ n i,
      ContinuousAt (A i n) z ∧ ‖A i n z‖ ≤ K := by
  choose K hK hk using fun i => quaternionControl (hA i)
  refine ⟨∑ i, K i, Finset.sum_nonneg (fun i _ => hK i), ?_⟩
  filter_upwards [Filter.eventually_all.mpr hk] with z hz
  intro n i
  have hi : K i ≤ ∑ j, K j :=
    Finset.single_le_sum (f := K) (fun j _ => hK j) (Finset.mem_univ i)
  exact ⟨(hz i n).1, (hz i n).2.trans hi⟩

private theorem threeRows {x : E4} {B C T : Fin 4 → ℕ → E4 → Quaternion ℝ}
    (hB : ∀ i, StrongReadAt 3 x (B i))
    (hC : ∀ i, StrongReadAt 3 x (C i))
    (hT : ∀ i, StrongReadAt 3 x (T i)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ z in 𝓝 x, ∀ n i,
      ContinuousAt (B i n) z ∧ ContinuousAt (C i n) z ∧ ContinuousAt (T i n) z ∧
      ‖B i n z‖ ≤ L ∧ ‖C i n z‖ ≤ L ∧ ‖T i n z‖ ≤ L := by
  obtain ⟨b, hb, h₁⟩ := rowControl hB
  obtain ⟨c, hc, h₂⟩ := rowControl hC
  obtain ⟨t, ht, h₃⟩ := rowControl hT
  refine ⟨b + c + t, add_nonneg (add_nonneg hb hc) ht, ?_⟩
  filter_upwards [h₁, h₂, h₃] with z hzb hzc hzt
  intro n i
  obtain ⟨hbc, hbb⟩ := hzb n i
  obtain ⟨hcc, hcb⟩ := hzc n i
  obtain ⟨htc, htb⟩ := hzt n i
  exact ⟨hbc, hcc, htc, hbb.trans (by linarith), hcb.trans (by linarith),
    htb.trans (by linarith)⟩

/-- Choose the spatial window only after fixing a common coefficient bound.
The extra one in the denominator also covers vanishing coefficients. -/
private theorem smallWindow {x : E4} {U : Set E4} (hu : U ∈ 𝓝 x)
    (p : E4 → Prop) (hp : ∀ᶠ z in 𝓝 x, p z) (L : ℝ) (hL : 0 ≤ L) :
    ∃ V : Set E4, IsOpen V ∧ V ⊆ U ∧ (∀ z ∈ V, p z) ∧
      ∃ r : ℝ, 0 < r ∧ 256 * r * L ≤ 1 ∧ Metric.closedBall x (4 * r) ⊆ V := by
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hu (show {z | p z} ∈ 𝓝 x from hp))
  let r := min (s / 8) (1 / (256 * (L + 1)))
  have hr : 0 < r := by
    unfold r
    positivity
  have hr₁ : r ≤ s / 8 := min_le_left _ _
  have hr₂ : r ≤ 1 / (256 * (L + 1)) := min_le_right _ _
  refine ⟨Metric.ball x s, Metric.isOpen_ball, fun _ hz => (hsub hz).1,
    fun _ hz => (hsub hz).2, r, hr, ?_, ?_⟩
  · have hh := (le_div_iff₀ (show 0 < 256 * (L + 1) by positivity)).mp hr₂
    nlinarith
  · exact Metric.closedBall_subset_ball (by linarith)

/-- Restrict the actual comparison and its error together. Finiteness on the
larger domain is needed before applying monotonicity of the real conversion. -/
private theorem restrictComparison {μ ν : Measure E4} (hle : μ ≤ ν)
    (W b : ℕ → E4 → Quaternion ℝ)
    (hm : ∀ n, MemLp (W n) 2 ν ∧ (∀ᵐ z ∂ν, ‖b n z‖ = 1) ∧ MemLp (W n - b n) 2 ν)
    (hl : Tendsto (fun n => (eLpNorm (W n - b n) 2 ν).toReal) atTop (𝓝 0)) :
    (∀ n, MemLp (W n) 2 μ ∧ (∀ᵐ z ∂μ, ‖b n z‖ = 1) ∧ MemLp (W n - b n) 2 μ) ∧
    Tendsto (fun n => (eLpNorm (W n - b n) 2 μ).toReal) atTop (𝓝 0) := by
  constructor
  · intro n
    obtain ⟨hw, hb, he⟩ := hm n
    exact ⟨hw.mono_measure hle, ae_mono hle hb, he.mono_measure hle⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => ENNReal.toReal_nonneg) ?_
    intro n
    exact ENNReal.toReal_mono (hm n).2.2.eLpNorm_lt_top.ne
      (eLpNorm_mono_measure _ hle)

/-- Equality of integrals is unconditional since both are integrals of the
same full-space function extended by its already zero values. -/
private theorem supportedIntegral {S O : Set E4} (hso : S ⊆ O)
    {φ : E4 → Quaternion ℝ} (hs : tsupport φ ⊆ S)
    (g : E4 → ℝ) (hg : ∀ z, z ∉ tsupport φ → g z = 0) :
    (∫ z, g z ∂(volume.restrict S)) = ∫ z, g z ∂(volume.restrict O) := by
  have hsmall : ∀ z, z ∉ S → g z = 0 :=
    fun z hz => hg z fun h => hz (hs h)
  have hlarge : ∀ z, z ∉ O → g z = 0 :=
    fun z hz => hg z fun h => hz (hso (hs h))
  calc
    _ = ∫ z, g z ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hsmall
    _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero hlarge).symm

private theorem restrictTest {S O : Set E4} (hso : S ⊆ O)
    (B C T : Fin 4 → ℕ → E4 → Quaternion ℝ) (W : ℕ → E4 → Quaternion ℝ) :
    let d := fun (i : Fin 4) (φ : E4 → Quaternion ℝ) (z : E4) =>
      fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ))
    let D := fun n i φ z => d i φ z + B i n z * φ z - φ z * C i n z
    (∀ n (φ : E4 → Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∀ i, (∫ z, ⟪T i n z, φ z⟫_ℝ ∂(volume.restrict O)) +
        (∫ z, ⟪W n z, D n i φ z⟫_ℝ ∂(volume.restrict O)) = 0) →
    ∀ n (φ : E4 → Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
      ∀ i, (∫ z, ⟪T i n z, φ z⟫_ℝ ∂(volume.restrict S)) +
        (∫ z, ⟪W n z, D n i φ z⟫_ℝ ∂(volume.restrict S)) = 0 := by
  intro d D htest n φ hφ hk hs i
  have hfirst : ∀ z, z ∉ tsupport φ → ⟪T i n z, φ z⟫_ℝ = 0 := by
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport hz, inner_zero_right]
  have hsecond : ∀ z, z ∉ tsupport φ → ⟪W n z, D n i φ z⟫_ℝ = 0 := by
    intro z hz
    have hd : d i φ z = 0 := by
      unfold d
      rw [fderiv_of_notMem_tsupport ℝ hz]
      rfl
    unfold D
    rw [hd, image_eq_zero_of_notMem_tsupport hz, mul_zero, zero_mul, add_zero,
      sub_zero, inner_zero_right]
  rw [supportedIntegral hso hs (fun z => ⟪T i n z, φ z⟫_ℝ) hfirst,
    supportedIntegral hso hs (fun z => ⟪W n z, D n i φ z⟫_ℝ) hsecond]
  exact htest n φ hφ hk (hs.trans hso) i

theorem all_three_strong_rows_supply_one_window_for_the_off_axis_test :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
    let Z := {z : E4 | (WithLp.ofLp (split z)).2 = 0}
    ∀ U : Set E4, IsOpen U → U ⊆ Metric.ball (0 : E4) 1 →
      ∀ x ∈ U,
      let O := U \ Z
      let ν := (volume : Measure E4).restrict O
      ∀ (B C T : Fin 4 → ℕ → E4 → Quaternion ℝ) (W b : ℕ → E4 → Quaternion ℝ),
        (∀ i, StrongReadAt 3 x (B i)) →
        (∀ i, StrongReadAt 3 x (C i)) →
        (∀ i, StrongReadAt 3 x (T i)) →
        (∀ n i z, z ∈ U → (B i n z).re = 0 ∧ (C i n z).re = 0) →
        (∀ n, MemLp (W n) 2 ν ∧ (∀ᵐ z ∂ν, ‖b n z‖ = 1) ∧ MemLp (W n - b n) 2 ν) →
        Tendsto (fun n => (eLpNorm (W n - b n) 2 ν).toReal) atTop (𝓝 0) →
        let d := fun (i : Fin 4) (φ : E4 → Quaternion ℝ) (z : E4) =>
          fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ))
        let D := fun n i φ z => d i φ z + B i n z * φ z - φ z * C i n z
        (∀ n (φ : E4 → Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
          ∀ i, (∫ z, ⟪T i n z, φ z⟫_ℝ ∂ν) + (∫ z, ⟪W n z, D n i φ z⟫_ℝ ∂ν) = 0) →
        ∃ U' : Set E4, IsOpen U' ∧ U' ⊆ U ∧
          ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧ 256 * r * L ≤ 1 ∧ Metric.closedBall x (4 * r) ⊆ U' ∧
          let O' := U' \ Z
          let ν' := (volume : Measure E4).restrict O'
          (∀ n i, ContinuousOn (B i n) U' ∧ ContinuousOn (C i n) U' ∧ ContinuousOn (T i n) U') ∧
          (∀ n i z, z ∈ U' → (B i n z).re = 0 ∧ (C i n z).re = 0 ∧
            ‖B i n z‖ ≤ L ∧ ‖C i n z‖ ≤ L ∧ ‖T i n z‖ ≤ L) ∧
          (∀ n, MemLp (W n) 2 ν' ∧ (∀ᵐ z ∂ν', ‖b n z‖ = 1) ∧ MemLp (W n - b n) 2 ν') ∧
          Tendsto (fun n => (eLpNorm (W n - b n) 2 ν').toReal) atTop (𝓝 0) ∧
          (∀ n (φ : E4 → Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O' →
            ∀ i, (∫ z, ⟪T i n z, φ z⟫_ℝ ∂ν') + (∫ z, ⟪W n z, D n i φ z⟫_ℝ ∂ν') = 0) := by
  intro split Z U hU _ x hx O ν B C T W b hB hC hT hre hm hl d D htest
  obtain ⟨L, hL, hp⟩ := threeRows hB hC hT
  obtain ⟨V, hv, hvu, hall, r, hr, hsmall, hclosed⟩ :=
    smallWindow (hU.mem_nhds hx) _ hp L hL
  have hsub : V \ Z ⊆ O := fun _ hz => ⟨hvu hz.1, hz.2⟩
  have hle : (volume : Measure E4).restrict (V \ Z) ≤ ν :=
    Measure.restrict_mono hsub le_rfl
  obtain ⟨hm', hl'⟩ := restrictComparison hle W b hm hl
  refine ⟨V, hv, hvu, r, L, hr, hL, hsmall, hclosed, ?_, ?_, hm', hl',
    restrictTest hsub B C T W htest⟩
  · intro n i
    exact ⟨fun z hz => (hall z hz n i).1.continuousWithinAt,
      fun z hz => (hall z hz n i).2.1.continuousWithinAt,
      fun z hz => (hall z hz n i).2.2.1.continuousWithinAt⟩
  · intro n i z hz
    obtain ⟨hb, hc⟩ := hre n i z (hvu hz)
    exact ⟨hb, hc, (hall z hz n i).2.2.2⟩

private theorem checkedExpected :
  ∀ (split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)),
    let Z := {z : E4 | (WithLp.ofLp (split z)).2 = 0}
    ∀ U : Set E4, IsOpen U → U ⊆ Metric.ball (0 : E4) 1 →
      ∀ x ∈ U,
      let O := U \ Z
      let ν := (volume : Measure E4).restrict O
      ∀ (B C T : Fin 4 → ℕ → E4 → Quaternion ℝ) (W b : ℕ → E4 → Quaternion ℝ),
        (∀ i, StrongReadAt 3 x (B i)) →
        (∀ i, StrongReadAt 3 x (C i)) →
        (∀ i, StrongReadAt 3 x (T i)) →
        (∀ n i z, z ∈ U → (B i n z).re = 0 ∧ (C i n z).re = 0) →
        (∀ n, MemLp (W n) 2 ν ∧ (∀ᵐ z ∂ν, ‖b n z‖ = 1) ∧ MemLp (W n - b n) 2 ν) →
        Tendsto (fun n => (eLpNorm (W n - b n) 2 ν).toReal) atTop (𝓝 0) →
        let d := fun (i : Fin 4) (φ : E4 → Quaternion ℝ) (z : E4) =>
          fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ))
        let D := fun n i φ z => d i φ z + B i n z * φ z - φ z * C i n z
        (∀ n (φ : E4 → Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
          ∀ i, (∫ z, ⟪T i n z, φ z⟫_ℝ ∂ν) + (∫ z, ⟪W n z, D n i φ z⟫_ℝ ∂ν) = 0) →
        ∃ U' : Set E4, IsOpen U' ∧ U' ⊆ U ∧
          ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧ 256 * r * L ≤ 1 ∧ Metric.closedBall x (4 * r) ⊆ U' ∧
          let O' := U' \ Z
          let ν' := (volume : Measure E4).restrict O'
          (∀ n i, ContinuousOn (B i n) U' ∧ ContinuousOn (C i n) U' ∧ ContinuousOn (T i n) U') ∧
          (∀ n i z, z ∈ U' → (B i n z).re = 0 ∧ (C i n z).re = 0 ∧
            ‖B i n z‖ ≤ L ∧ ‖C i n z‖ ≤ L ∧ ‖T i n z‖ ≤ L) ∧
          (∀ n, MemLp (W n) 2 ν' ∧ (∀ᵐ z ∂ν', ‖b n z‖ = 1) ∧ MemLp (W n - b n) 2 ν') ∧
          Tendsto (fun n => (eLpNorm (W n - b n) 2 ν').toReal) atTop (𝓝 0) ∧
          (∀ n (φ : E4 → Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O' →
            ∀ i, (∫ z, ⟪T i n z, φ z⟫_ℝ ∂ν') + (∫ z, ⟪W n z, D n i φ z⟫_ℝ ∂ν') = 0) := all_three_strong_rows_supply_one_window_for_the_off_axis_test

end KnotHolonomy.ProofExecution20261113.OriginalAllThreeStrongRowsSupplyOneWindowForTheOffAxisTest
