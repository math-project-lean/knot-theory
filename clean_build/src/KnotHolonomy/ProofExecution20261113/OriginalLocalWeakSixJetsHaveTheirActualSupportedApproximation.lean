import KnotHolonomy.ProofExecution20261113.OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation

universe u

open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4 Ball μ D)
open OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation (weakSixDirection)

def weakSixLocalDirection {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : Set E4) (f g : E4 → E) (i : Fin 4) : Prop :=
  let μO := (volume : Measure E4).restrict O
  ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
    (∫ x, φ x • g x ∂μO) = -(∫ x, D φ i x • f x ∂μO)

def strongSixOnWindow {E : Type u} [NormedAddCommGroup E]
    (W : Set E4) (f : ℕ → E4 → E) (F : E4 → E) : Prop :=
  let μW := (volume : Measure E4).restrict W
  (∀ n, MemLp (f n) 6 μW) ∧ MemLp F 6 μW ∧
    Tendsto (fun n => eLpNorm (fun x => f n x - F x) 6 μW) atTop (𝓝 0)

def ExpectedActualLocalWeakSixRowsHaveTheirSameSupportedProductJet : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (O : Set E4) (χ : E4 → ℝ) (f : E4 → E)
    (g : Fin 4 → E4 → E) (h : Fin 4 → Fin 4 → E4 → E),
    let μO := (volume : Measure E4).restrict O
    let a := fun x => χ x • f x
    let b := fun i x => D χ i x • f x + χ x • g i x
    let q := fun j i x => D (D χ i) j x • f x + D χ i x • g j x +
       D χ j x • g i x + χ x • h j i x
    IsOpen O → O ⊆ Ball → ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
    MemLp f 6 μO → (∀ i, MemLp (g i) 6 μO ∧ weakSixLocalDirection O f (g i) i) →
    (∀ j i, MemLp (h j i) 6 μO ∧ weakSixLocalDirection O (g i) (h j i) j) →
    MemLp a 6 μ ∧ (∀ i, MemLp (b i) 6 μ ∧ weakSixDirection a (b i) i) ∧
    (∀ j i, MemLp (q j i) 6 μ ∧ weakSixDirection (b i) (q j i) j) ∧
    (ContinuousOn f O → (∀ i, ContinuousOn (g i) O) →
      ContinuousOn a Ball ∧ ∀ i, ContinuousOn (b i) Ball)

def ExpectedActualLocalWeakSixJetsHaveTheirSameCompactWindowApproximation : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (O K W : Set E4) (f : E4 → E) (g : Fin 4 → E4 → E)
    (h : Fin 4 → Fin 4 → E4 → E),
    let μO := (volume : Measure E4).restrict O
    IsOpen O → O ⊆ Ball → IsCompact K → K ⊆ O →
    MeasurableSet W → W ⊆ K → ContinuousOn f O → (∀ i, ContinuousOn (g i) O) →
    MemLp f 6 μO → (∀ i, MemLp (g i) 6 μO ∧ weakSixLocalDirection O f (g i) i) →
    (∀ j i, MemLp (h j i) 6 μO ∧ weakSixLocalDirection O (g i) (h j i) j) →
    ∃ F : ℕ → E4 → E,
      (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n)) ∧
      TendstoUniformlyOn F f atTop K ∧
      (∀ i, TendstoUniformlyOn (fun n => D (F n) i) (g i) atTop K) ∧
      strongSixOnWindow W F f ∧
      (∀ i, strongSixOnWindow W (fun n => D (F n) i) (g i)) ∧
      (∀ j i, strongSixOnWindow W (fun n => D (D (F n) i) j) (h j i)) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ n x, x ∈ W → ∀ i, ‖D (F n) i x‖ ≤ M ∧ ‖g i x‖ ≤ M

open OriginalWeakSixJetsHaveTheirActualSmoothInteriorApproximation
  (IsStrongSixApproximation the_actual_weak_six_jet_has_its_one_smooth_interior_approximation)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (the_actual_compact_overlap_has_its_common_supported_cutoff)

local instance : IsFiniteMeasure μ :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem smooth_direction {χ : E4 → ℝ} (hχ : ContDiff ℝ ∞ χ) (i : Fin 4) :
    ContDiff ℝ ∞ (D χ i) :=
  (hχ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem compact_direction {χ : E4 → ℝ} (hχ : HasCompactSupport χ) (i : Fin 4) :
    HasCompactSupport (D χ i) :=
  hχ.fderiv_apply ℝ (S4StereographicMetric.basis i)

private theorem support_direction_subset (χ : E4 → ℝ) (i : Fin 4) :
    tsupport (D χ i) ⊆ tsupport χ :=
  tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis i)

private theorem memLp_cutoff_smul {ν : Measure E4} {χ : E4 → ℝ} {f : E4 → E}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hf : MemLp f 6 ν) :
    MemLp (fun x => χ x • f x) 6 ν :=
  (hχ.memLp_top_of_hasCompactSupport hχc ν).smul hf

private theorem integrable_cutoff_smul {ν : Measure E4} [IsFiniteMeasure ν]
    {χ : E4 → ℝ} {f : E4 → E}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hf : MemLp f 6 ν) :
    Integrable (fun x => χ x • f x) ν :=
  (memLp_cutoff_smul hχ hχc hf).integrable (by norm_num)

private theorem memLp_supported_smul {O : Set E4} {χ : E4 → ℝ} {f : E4 → E}
    (hO : IsOpen O) (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχO : tsupport χ ⊆ O) (hf : MemLp f 6 (volume.restrict O)) :
    MemLp (fun x => χ x • f x) 6 μ := by
  have hprod := memLp_cutoff_smul hχ hχc hf
  have hindicator := (memLp_indicator_iff_restrict hO.measurableSet).2 hprod
  have heq : O.indicator (fun x => χ x • f x) = fun x => χ x • f x := by
    funext x
    by_cases hx : x ∈ O
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx,
        image_eq_zero_of_notMem_tsupport (fun h => hx (hχO h)), zero_smul]
  rw [heq] at hindicator
  exact hindicator.mono_measure Measure.restrict_le_self

private theorem continuous_supported_smul {O : Set E4} {χ : E4 → ℝ} {f : E4 → E}
    (hO : IsOpen O) (hχ : Continuous χ) (hχO : tsupport χ ⊆ O)
    (hf : ContinuousOn f O) : Continuous (fun x => χ x • f x) :=
  (hχ.continuousOn.smul hf).continuous_of_tsupport_subset hO
    ((tsupport_smul_subset_left χ f).trans hχO)

private theorem weak_supported_product {O : Set E4} {χ : E4 → ℝ} {f g : E4 → E}
    [CompleteSpace E] (hOB : O ⊆ Ball)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχO : tsupport χ ⊆ O)
    (hf : MemLp f 6 (volume.restrict O)) (hg : MemLp g 6 (volume.restrict O))
    {i : Fin 4} (hweak : weakSixLocalDirection O f g i) :
    weakSixDirection (fun x => χ x • f x)
      (fun x => D χ i x • f x + χ x • g x) i := by
  intro φ hφ hφc _
  let ν : Measure E4 := volume.restrict O
  let : IsFiniteMeasure ν :=
    ⟨(Measure.restrict_mono hOB le_rfl Set.univ).trans_lt (measure_lt_top μ _)⟩
  let A : E4 → E := fun x => φ x • (D χ i x • f x)
  let B : E4 → E := fun x => φ x • (χ x • g x)
  let C : E4 → E := fun x => D φ i x • (χ x • f x)
  have hA : Integrable A ν :=
    integrable_cutoff_smul hφ.continuous hφc
      (memLp_cutoff_smul (smooth_direction hχ i).continuous (compact_direction hχc i) hf)
  have hB : Integrable B ν :=
    integrable_cutoff_smul hφ.continuous hφc (memLp_cutoff_smul hχ.continuous hχc hg)
  have hC : Integrable C ν :=
    integrable_cutoff_smul (smooth_direction hφ i).continuous (compact_direction hφc i)
      (memLp_cutoff_smul hχ.continuous hχc hf)
  let ψ : E4 → ℝ := fun x => χ x * φ x
  have hψc : HasCompactSupport ψ := hχc.mul_right
  have hψO : tsupport ψ ⊆ O := tsupport_mul_subset_left.trans hχO
  have hweak' := hweak ψ (hχ.mul hφ) hψc hψO
  change (∫ x, ψ x • g x ∂ν) = -(∫ x, D ψ i x • f x ∂ν) at hweak'
  have hleft : (fun x => ψ x • g x) = B := by
    funext x
    dsimp [ψ, B]
    rw [mul_comm, mul_smul]
  have hright : (fun x => D ψ i x • f x) = fun x => C x + A x := by
    funext x
    change fderiv ℝ (fun y => χ y * φ y) x (S4StereographicMetric.basis i) • f x = _
    rw [fderiv_fun_mul (hχ.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul,
      add_smul]
    dsimp [A, C, D]
    rw [smul_smul, smul_smul, mul_comm (χ x)]
  rw [hleft, hright, integral_add hC hA] at hweak'
  have hzero (x : E4) (hx : x ∉ O) : χ x = 0 ∧ D χ i x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport (fun h => hx (hχO h)),
      image_eq_zero_of_notMem_tsupport (fun h => hx (hχO (support_direction_subset χ i h)))⟩
  have hleftRestrict : (∫ x, A x + B x ∂μ) = ∫ x, A x + B x ∂ν :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Metric.isOpen_ball.measurableSet hOB
      (fun x hx => by simp [A, B, (hzero x hx.2).1, (hzero x hx.2).2])
  have hrightRestrict : (∫ x, C x ∂μ) = ∫ x, C x ∂ν :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Metric.isOpen_ball.measurableSet hOB
      (fun x hx => by simp [C, (hzero x hx.2).1])
  simpa only [smul_add] using (show (∫ x, A x + B x ∂μ) = -(∫ x, C x ∂μ) by
    rw [hleftRestrict, hrightRestrict, integral_add hA hB, hweak']
    abel)

private theorem weak_add_rows [CompleteSpace E] {a b c d : E4 → E}
    (ha : MemLp a 6 μ) (hb : MemLp b 6 μ) (hc : MemLp c 6 μ) (hd : MemLp d 6 μ)
    {i : Fin 4} (hab : weakSixDirection a b i) (hcd : weakSixDirection c d i) :
    weakSixDirection (fun x => a x + c x) (fun x => b x + d x) i := by
  intro φ hφ hφc hφB
  simp only [smul_add]
  rw [integral_add (integrable_cutoff_smul hφ.continuous hφc hb)
      (integrable_cutoff_smul hφ.continuous hφc hd),
    integral_add
      (integrable_cutoff_smul (smooth_direction hφ i).continuous (compact_direction hφc i) ha)
      (integrable_cutoff_smul (smooth_direction hφ i).continuous (compact_direction hφc i) hc),
    hab φ hφ hφc hφB, hcd φ hφ hφc hφB, neg_add]

theorem the_actual_local_weak_six_rows_have_their_same_supported_product_jet :
    ExpectedActualLocalWeakSixRowsHaveTheirSameSupportedProductJet.{u} := by
  intro E _ _ _ O χ f g h
  dsimp only
  intro hO hOB hχ hχc hχO hf hg hh
  have hχ₁ i := smooth_direction hχ i
  have hχc₁ i := compact_direction hχc i
  have hχO₁ i := (support_direction_subset χ i).trans hχO
  have hχO₂ j i := (support_direction_subset (D χ i) j).trans (hχO₁ i)
  have ha := memLp_supported_smul hO hχ.continuous hχc hχO hf
  have hbf i := memLp_supported_smul hO (hχ₁ i).continuous (hχc₁ i) (hχO₁ i) hf
  have hbg i := memLp_supported_smul hO hχ.continuous hχc hχO (hg i).1
  have hqf j i := memLp_supported_smul hO (smooth_direction (hχ₁ i) j).continuous
    (compact_direction (hχc₁ i) j) (hχO₂ j i) hf
  have hqg j i := memLp_supported_smul hO (hχ₁ i).continuous (hχc₁ i) (hχO₁ i) (hg j).1
  have hqh j i := memLp_supported_smul hO hχ.continuous hχc hχO (hh j i).1
  refine ⟨ha, fun i => ⟨(hbf i).add (hbg i), ?_⟩, fun j i => ⟨?_, ?_⟩, ?_⟩
  · exact weak_supported_product hOB hχ hχc hχO hf (hg i).1 (hg i).2
  · exact (((hqf j i).add (hqg j i)).add (hqg i j)).add (hqh j i)
  · simpa only [Pi.add_apply, add_assoc] using
      weak_add_rows (hbf i) ((hqf j i).add (hqg j i)) (hbg i) ((hqg i j).add (hqh j i))
        (weak_supported_product hOB (hχ₁ i) (hχc₁ i) (hχO₁ i) hf (hg j).1 (hg j).2)
        (weak_supported_product hOB hχ hχc hχO (hg i).1 (hh j i).1 (hh j i).2)
  · intro hfC hgC
    exact ⟨(continuous_supported_smul hO hχ.continuous hχO hfC).continuousOn,
      fun i => ((continuous_supported_smul hO (hχ₁ i).continuous (hχO₁ i) hfC).add
        (continuous_supported_smul hO hχ.continuous hχO (hgC i))).continuousOn⟩

private theorem direction_zero_on_open_of_eq_const {U : Set E4} {χ : E4 → ℝ} {c : ℝ}
    (hU : IsOpen U) (hconst : ∀ x ∈ U, χ x = c) (i : Fin 4) :
    ∀ x ∈ U, D χ i x = 0 := by
  intro x hx
  have hlocal : χ =ᶠ[𝓝 x] fun _ => c :=
    Filter.Eventually.mono (hU.mem_nhds hx) fun y hy => hconst y hy
  change fderiv ℝ χ x (S4StereographicMetric.basis i) = 0
  rw [hlocal.fderiv_eq, fderiv_const_apply, zero_apply]

private theorem restrict_strong_six {F : ℕ → E4 → E} {a f : E4 → E} {W : Set E4}
    (h : IsStrongSixApproximation F a) (hW : MeasurableSet W) (hWB : W ⊆ Ball)
    (heq : EqOn a f W) : strongSixOnWindow W F f := by
  let ν : Measure E4 := volume.restrict W
  have hle : ν ≤ μ := Measure.restrict_mono hWB le_rfl
  have ha : a =ᵐ[ν] f := ae_restrict_of_forall_mem hW heq
  refine ⟨fun n => (h.1 n).mono_measure hle, (memLp_congr_ae ha).mp (h.2.1.mono_measure hle), ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.2.2 (fun _ => zero_le) ?_
  intro n
  calc
    eLpNorm (fun x => F n x - f x) 6 ν = eLpNorm (fun x => F n x - a x) 6 ν :=
      eLpNorm_congr_ae (ha.symm.mono fun x hx => congrArg (F n x - ·) hx)
    _ ≤ eLpNorm (fun x => F n x - a x) 6 μ := eLpNorm_mono_measure _ hle

theorem the_actual_local_weak_six_jets_have_their_same_compact_window_approximation :
    ExpectedActualLocalWeakSixJetsHaveTheirSameCompactWindowApproximation.{u} := by
  intro E _ _ _ O K W f g h
  dsimp only
  intro hO hOB hK hKO hW hWK hfC hgC hf hg hh
  obtain ⟨χ, U, hU, hKU, _, hχ, hχc, hχO, hOne⟩ :=
    the_actual_compact_overlap_has_its_common_supported_cutoff K O hK hO hKO
  let a : E4 → E := fun x => χ x • f x
  let b : Fin 4 → E4 → E := fun i x => D χ i x • f x + χ x • g i x
  let q : Fin 4 → Fin 4 → E4 → E := fun j i x =>
    D (D χ i) j x • f x + D χ i x • g j x + D χ j x • g i x + χ x • h j i x
  have hrows := the_actual_local_weak_six_rows_have_their_same_supported_product_jet
    E O χ f g h hO hOB hχ hχc hχO hf hg hh
  obtain ⟨F, hF, hFa, hFb, hFq, hUniform⟩ :=
    the_actual_weak_six_jet_has_its_one_smooth_interior_approximation
      E a b q hrows.1 hrows.2.1 hrows.2.2.1
  obtain ⟨hFaK, hFbK, M, hM, hBound⟩ :=
    hUniform (hrows.2.2.2 hfC hgC).1 (hrows.2.2.2 hfC hgC).2 K hK (hKO.trans hOB)
  have hD i := direction_zero_on_open_of_eq_const hU hOne i
  have hD₂ j i := direction_zero_on_open_of_eq_const hU (hD i) j
  have ha : EqOn a f K := fun x hx => by simp [a, hOne x (hKU hx)]
  have hb (i : Fin 4) : EqOn (b i) (g i) K := fun x hx => by
    simp [b, hOne x (hKU hx), hD i x (hKU hx)]
  have hq (j i : Fin 4) : EqOn (q j i) (h j i) K := fun x hx => by
    simp [q, hOne x (hKU hx), hD i x (hKU hx), hD j x (hKU hx), hD₂ j i x (hKU hx)]
  have hWB := hWK.trans (hKO.trans hOB)
  refine ⟨F, hF, hFaK.congr_right ha, fun i => (hFbK i).congr_right (hb i),
    restrict_strong_six hFa hW hWB (ha.mono hWK),
    fun i => restrict_strong_six (hFb i) hW hWB ((hb i).mono hWK),
    fun j i => restrict_strong_six (hFq j i) hW hWB ((hq j i).mono hWK),
    M, hM, ?_⟩
  intro n x hx i
  simpa only [hb i (hWK hx)] using hBound n x (hWK hx) i

end KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation
