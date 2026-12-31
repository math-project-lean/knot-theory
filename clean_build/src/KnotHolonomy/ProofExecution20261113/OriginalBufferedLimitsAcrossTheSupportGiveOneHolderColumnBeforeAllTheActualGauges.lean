import KnotHolonomy.ProofExecution20261113.OriginalLocalUniformHolderBoundsAndActualUniformLimitsExtendOverEveryCompactPartOfAnOpenWindow

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 12500000
set_option maxHeartbeats 64000000
set_option maxRecDepth 26000
open private finite_half_cover finite_common_scale_and_bound extend_one_function from
  KnotHolonomy.ProofExecution20261113.OriginalLocalUniformHolderBoundsAndActualUniformLimitsExtendOverEveryCompactPartOfAnOpenWindow
set_option maxHeartbeats 184000000
set_option maxRecDepth 52000
set_option synthInstance.maxHeartbeats 1800000

namespace KnotHolonomy.ProofExecution20261113.OriginalBufferedLimitsAcrossTheSupportGiveOneHolderColumnBeforeAllTheActualGauges

private def patchControl
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W : Set E) (p : ℝ) (nextStep : Prop) (L : ℝ) (f : E → F) : Prop :=
  (∀ x ∈ W, ‖f x‖ ≤ L) ∧
  (∀ x ∈ W, ∀ y ∈ W, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
  (nextStep →
    (∀ x ∈ W, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
    ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)

-- Equality on an open patch identifies the two ambient derivatives,
-- including at points where differentiability has not yet been supplied.
private theorem transfer_open_patch
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E} (hW : IsOpen W)
    {p L : ℝ} {step : Prop}
    (Z : ℕ → E → F) (f : E → F)
    (ht : ∀ x ∈ W, Tendsto (fun m => Z m x) atTop (𝓝 (f x)))
    (hf : patchControl W p step L f) :
    let Y := fun x => limUnder atTop (fun m => Z m x)
    (∀ x ∈ W, Tendsto (fun m => Z m x) atTop (𝓝 (Y x))) ∧
    patchControl W p step L Y := by
  intro Y
  have hval : ∀ x ∈ W, Y x = f x := by
    intro x hx
    exact (ht x hx).limUnder_eq
  have hgerm : ∀ x ∈ W, Y =ᶠ[𝓝 x] f := by
    intro x hx
    exact Filter.eventually_of_mem (hW.mem_nhds hx) hval
  have hd : ∀ x ∈ W, fderiv ℝ Y x = fderiv ℝ f x := by
    intro x hx
    exact (hgerm x hx).fderiv_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hval x hx]
    exact ht x hx
  · intro x hx
    rw [hval x hx]
    exact hf.1 x hx
  · intro x hx y hy
    rw [hval x hx, hval y hy]
    exact hf.2.1 x hx y hy
  · intro hstep
    obtain ⟨hpoint, hinc⟩ := hf.2.2 hstep
    constructor
    · intro x hx
      rw [hd x hx]
      exact ⟨(hpoint x hx).1.congr_of_eventuallyEq (hgerm x hx), (hpoint x hx).2⟩
    · intro x hx y hy
      rw [hd x hx, hd y hy]
      exact hinc x hx y hy

-- This assertion about the derivative does not require the step flag.
private theorem zero_patch_germ
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E} (hW : IsOpen W)
    (Z : ℕ → E → F) (hz : ∀ x ∈ W, ∀ m, Z m x = 0) :
    let Y := fun x => limUnder atTop (fun m => Z m x)
    ∀ x ∈ W, Tendsto (fun m => Z m x) atTop (𝓝 (Y x)) ∧
      Y x = 0 ∧ HasFDerivAt Y (0 : E →L[ℝ] F) x ∧ fderiv ℝ Y x = 0 := by
  intro Y
  have ht : ∀ x ∈ W, Tendsto (fun m => Z m x) atTop (𝓝 (0 : F)) := by
    intro x hx
    have he : (fun m => Z m x) = fun _ => (0 : F) := funext (hz x hx)
    rw [he]
    exact tendsto_const_nhds
  have hv : ∀ x ∈ W, Y x = 0 := by
    intro x hx
    exact (ht x hx).limUnder_eq
  intro x hx
  have hg : Y =ᶠ[𝓝 x] (fun _ => (0 : F)) :=
    Filter.eventually_of_mem (hW.mem_nhds hx) hv
  have hd : HasFDerivAt Y (0 : E →L[ℝ] F) x :=
    (hasFDerivAt_const (0 : F) x).congr_of_eventuallyEq hg
  refine ⟨?_, hv x hx, hd, hd.fderiv⟩
  rw [hv x hx]
  exact ht x hx

private theorem zero_patch_control
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E} (hW : IsOpen W)
    (Z : ℕ → E → F) (hz : ∀ x ∈ W, ∀ m, Z m x = 0)
    (p : ℝ) (step : Prop) :
    let Y := fun x => limUnder atTop (fun m => Z m x)
    (∀ x ∈ W, Tendsto (fun m => Z m x) atTop (𝓝 (Y x))) ∧
    patchControl W p step 1 Y := by
  intro Y
  have hg := zero_patch_germ hW Z hz
  have hv : ∀ x ∈ W, Y x = 0 := fun x hx => (hg x hx).2.1
  have hd : ∀ x ∈ W, fderiv ℝ Y x = 0 := fun x hx => (hg x hx).2.2.2
  refine ⟨fun x hx => (hg x hx).1, ?_, ?_, ?_⟩
  · intro x hx
    rw [hv x hx, norm_zero]
    exact zero_le_one
  · intro x hx y hy
    rw [hv x hx, hv y hy, sub_self, norm_zero, one_mul]
    exact Real.rpow_nonneg dist_nonneg _
  · intro _
    constructor
    · intro x hx
      rw [hd x hx, norm_zero]
      exact ⟨(hg x hx).2.2.1, zero_le_one⟩
    · intro x hx y hy
      rw [hd x hx, hd y hy, sub_self, norm_zero, one_mul]
      exact Real.rpow_nonneg dist_nonneg _

private theorem extend_patch_control
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Set E) (r L : K → ℝ) (s : Finset K)
    (hcover : ∀ x ∈ K, ∃ i ∈ s, dist x i.val < r i / 2)
    (hr : ∀ i, 0 < r i)
    {b M C p : ℝ} {step : Prop}
    (hb : 0 < b) (hb1 : b ≤ 1)
    (hcommon : ∀ i ∈ s, b ≤ r i / 2 ∧ L i ≤ M)
    (hC : 0 < C) (hMC : M ≤ C) (hfar : 2 * M / b ^ p ≤ C)
    (hp : 0 < p) (Y : E → F)
    (hloc : ∀ i : K, patchControl (Metric.ball i.val (r i)) p step (L i) Y) :
    patchControl K p step C Y := by
  have hvalues := extend_one_function K r L s hcover hr hb hb1 hcommon
    hC hMC hfar hp le_rfl Y (fun i => ⟨(hloc i).1, (hloc i).2.1⟩)
  refine ⟨hvalues.1, hvalues.2, ?_⟩
  intro hstep
  have hpoint : ∀ i : K, ∀ x ∈ Metric.ball i.val (r i),
      HasFDerivAt Y (fderiv ℝ Y x) x ∧ ‖fderiv ℝ Y x‖ ≤ L i := by
    intro i
    exact ((hloc i).2.2 hstep).1
  have hinc : ∀ i : K, ∀ x ∈ Metric.ball i.val (r i),
      ∀ y ∈ Metric.ball i.val (r i),
        ‖fderiv ℝ Y x - fderiv ℝ Y y‖ ≤ L i * dist x y ^ p := by
    intro i
    exact ((hloc i).2.2 hstep).2
  have hderivs := extend_one_function K r L s hcover hr hb hb1 hcommon
    hC hMC hfar hp le_rfl (fderiv ℝ Y)
    (fun i => ⟨fun x hx => (hpoint i x hx).2, hinc i⟩)
  refine ⟨?_, hderivs.2⟩
  intro x hx
  let i : K := ⟨x, hx⟩
  have hxi : x ∈ Metric.ball i.val (r i) := Metric.mem_ball_self (hr i)
  exact ⟨(hpoint i x hxi).1, hderivs.1 x hx⟩

theorem one_column_controls_the_actual_pointwise_limit_and_its_derivative_after_support_and_patch_gluing :
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F],
    ∀ (K S : Set E), IsCompact K →
    ∀ (allowed : ℝ → Prop → (ℕ → E → F) → Prop),
    let control := fun (W : Set E) (p : ℝ) (nextStep : Prop) (L : ℝ) (f : E → F) =>
      (∀ x ∈ W, ‖f x‖ ≤ L) ∧
      (∀ x ∈ W, ∀ y ∈ W, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
      (nextStep →
        (∀ x ∈ W, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
        ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
    (∀ x ∈ K, x ∉ S →
      ∃ r : ℝ, 0 < r ∧
        ∀ (p : ℝ) (nextStep : Prop) (Z : ℕ → E → F), allowed p nextStep Z →
          ∀ y ∈ Metric.ball x r, ∀ m, Z m y = 0) →
    (∀ x ∈ K ∩ S, ∃ r L : ℝ, 0 < r ∧ 0 < L ∧
      ∀ (p : ℝ), 0 < p → p ≤ 1 → ∀ (nextStep : Prop) (Z : ℕ → E → F),
        allowed p nextStep Z →
        ∃ f : E → F,
          (∀ y ∈ Metric.ball x r, Tendsto (fun m => Z m y) atTop (𝓝 (f y))) ∧
          control (Metric.ball x r) p nextStep L f) →
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℝ), 0 < p → p ≤ 1 → ∀ (nextStep : Prop) (Z : ℕ → E → F),
        allowed p nextStep Z →
        let Y := fun x => limUnder atTop (fun m => Z m x)
        (∀ x ∈ K, Tendsto (fun m => Z m x) atTop (𝓝 (Y x))) ∧
        (∀ x ∈ K, x ∉ S → Y x = 0 ∧ fderiv ℝ Y x = 0) ∧
        control K p nextStep C Y := by
  intro E F _ _ _ _ K S hK allowed control hoff hon
  -- Select radii at every centre without choosing an exponent or a sequence.
  have hpatch : ∀ i : K, ∃ r L : ℝ, 0 < r ∧ 0 < L ∧
      ∀ (p : ℝ), 0 < p → p ≤ 1 → ∀ (step : Prop) (Z : ℕ → E → F),
        allowed p step Z →
        let Y := fun x => limUnder atTop (fun m => Z m x)
        (∀ x ∈ Metric.ball i.val r, Tendsto (fun m => Z m x) atTop (𝓝 (Y x))) ∧
        patchControl (Metric.ball i.val r) p step L Y := by
    intro i
    by_cases hi : i.val ∈ S
    · obtain ⟨r, L, hr, hL, hlocal⟩ := hon i.val ⟨i.property, hi⟩
      refine ⟨r, L, hr, hL, ?_⟩
      intro p hp hp1 step Z hZ
      obtain ⟨f, ht, hf⟩ := hlocal p hp hp1 step Z hZ
      exact transfer_open_patch Metric.isOpen_ball Z f ht
        (show patchControl (Metric.ball i.val r) p step L f from hf)
    · obtain ⟨r, hr, hz⟩ := hoff i.val i.property hi
      refine ⟨r, 1, hr, zero_lt_one, ?_⟩
      intro p _ _ step Z hZ
      exact zero_patch_control Metric.isOpen_ball Z (hz p step Z hZ) p step
  let r : K → ℝ := fun i => Classical.choose (hpatch i)
  have hrad := fun i : K => Classical.choose_spec (hpatch i)
  let L : K → ℝ := fun i => Classical.choose (hrad i)
  have hdata := fun i : K => Classical.choose_spec (hrad i)
  have hr : ∀ i, 0 < r i := fun i => (hdata i).1
  obtain ⟨s, hcover⟩ := finite_half_cover K hK r hr
  obtain ⟨b, M, hb, hb1, hM, hcommon⟩ :=
    finite_common_scale_and_bound r L hr s
  -- Use exponent one only for the fixed denominator of the distant-pair bound.
  let C : ℝ := max M (2 * M / b ^ (1 : ℝ))
  have hMC : M ≤ C := le_max_left _ _
  have hC : 0 < C := hM.trans_le hMC
  refine ⟨C, hC, ?_⟩
  intro p hp hp1 step Z hZ Y
  have hfar : 2 * M / b ^ p ≤ C := by
    have hpow : b ^ (1 : ℝ) ≤ b ^ p :=
      Real.rpow_le_rpow_of_exponent_ge hb hb1 hp1
    calc
      2 * M / b ^ p ≤ 2 * M / b ^ (1 : ℝ) :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hM.le)
          (Real.rpow_pos_of_pos hb _) hpow
      _ ≤ C := le_max_right _ _
  have hactual : ∀ i : K,
      (∀ x ∈ Metric.ball i.val (r i), Tendsto (fun m => Z m x) atTop (𝓝 (Y x))) ∧
      patchControl (Metric.ball i.val (r i)) p step (L i) Y := by
    intro i
    exact (hdata i).2.2 p hp hp1 step Z hZ
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    let i : K := ⟨x, hx⟩
    have hxi : x ∈ Metric.ball i.val (r i) := Metric.mem_ball_self (hr i)
    exact (hactual i).1 x hxi
  · intro x hx hxs
    obtain ⟨a, ha, hz⟩ := hoff x hx hxs
    have hg := zero_patch_germ Metric.isOpen_ball Z (hz p step Z hZ)
      x (Metric.mem_ball_self ha)
    exact ⟨hg.2.1, hg.2.2.2⟩
  · exact extend_patch_control K r L s hcover hr hb hb1 hcommon
      hC hMC hfar hp Y (fun i => (hactual i).2)

end KnotHolonomy.ProofExecution20261113.OriginalBufferedLimitsAcrossTheSupportGiveOneHolderColumnBeforeAllTheActualGauges
