import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.InnerProductSpace.PiL2
import KnotHolonomy.ProofExecution20261113.S4ChartCompactlySupportedDivergence
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallScalarMeanSatisfiesSobolevPoincare

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallScalarWeakCoreHasItsCompleteMeanZeroH1

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B949:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_bd8db9d22c95_B949_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open scoped InnerProductSpace

private abbrev E := S4StereographicMetric.E4
private abbrev B : Set E := Metric.ball 0 1
private abbrev K : Set E := Metric.closedBall 0 1
private abbrev μ : Measure E := volume.restrict B
private abbrev b := S4StereographicMetric.basis
private abbrev V : ℝ := (μ Set.univ).toReal
private abbrev F := Lp ℝ 2 μ
private abbrev A := PiLp 2 (fun _ : Fin 5 => F)
private abbrev d (f : E → ℝ) (i : Fin 4) (x : E) := fderiv ℝ f x (b i)

private theorem unitBall_mass :
    0 < V ∧ μ Set.univ < ⊤ :=
  ⟨OriginalUnitBallScalarMeanSatisfiesSobolevPoincare.the_actual_unit_ball_mean_controls_the_same_scalar_by_its_gradient.1,
    OriginalUnitBallScalarMeanSatisfiesSobolevPoincare.the_actual_unit_ball_mean_controls_the_same_scalar_by_its_gradient.2.1⟩

local instance unitBallFinite : IsFiniteMeasure μ := ⟨unitBall_mass.2⟩

private def Smooth : Set A := {a | ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
  ((a 0 : F) : E → ℝ) =ᵐ[μ] f ∧
  ∀ i : Fin 4, ((a i.succ : F) : E → ℝ) =ᵐ[μ] d f i}

private def Weak : Set A := {a | ∀ φ : E → ℝ,
  ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
  ∀ i : Fin 4, (∫ x : E, (a i.succ : F) x * φ x ∂μ) =
    -(∫ x : E, (a 0 : F) x * d φ i x ∂μ)}

private theorem zero_read : ((0 : F) : E → ℝ) =ᵐ[μ] (fun _ => 0) :=
  Lp.coeFn_zero ℝ 2 μ

private theorem d_const (t : ℝ) (i : Fin 4) : d (fun _ : E => t) i = 0 := by
  funext x
  unfold d
  rw [fderiv_fun_const]
  exact zero_apply _

private def smoothSubmodule : Submodule ℝ A where
  carrier := Smooth
  zero_mem' := by
    refine ⟨fun _ => 0, contDiff_const, zero_read, fun i => ?_⟩
    rw [d_const]
    exact zero_read
  add_mem' := by
    intro a c ha hc
    obtain ⟨f,hf,hf0,hfd⟩ := ha
    obtain ⟨g,hg,hg0,hgd⟩ := hc
    refine ⟨fun x => f x + g x, hf.add hg, ?_, fun i => ?_⟩
    · filter_upwards [Lp.coeFn_add (a 0) (c 0), hf0, hg0] with x h h₁ h₂
      change ((a 0 + c 0 : F) : E → ℝ) x = _
      change ((a 0 + c 0 : F) : E → ℝ) x = (a 0 : F) x + (c 0 : F) x at h
      exact h.trans (congrArg₂ (· + ·) h₁ h₂)
    · filter_upwards [Lp.coeFn_add (a i.succ) (c i.succ), hfd i, hgd i] with x h h₁ h₂
      change ((a i.succ + c i.succ : F) : E → ℝ) x = _
      change ((a i.succ + c i.succ : F) : E → ℝ) x = (a i.succ : F) x + (c i.succ : F) x at h
      rw [h, h₁, h₂]
      unfold d
      rw [fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x), add_apply]
  smul_mem' := by
    intro t a ha
    obtain ⟨f,hf,hf0,hfd⟩ := ha
    refine ⟨fun x => t • f x, hf.const_smul t, ?_, fun i => ?_⟩
    · filter_upwards [Lp.coeFn_smul t (a 0), hf0] with x h h₁
      change ((t • a 0 : F) : E → ℝ) x = _
      change ((t • a 0 : F) : E → ℝ) x = t • (a 0 : F) x at h
      exact h.trans (congrArg (t • ·) h₁)
    · filter_upwards [Lp.coeFn_smul t (a i.succ), hfd i] with x h h₁
      change ((t • a i.succ : F) : E → ℝ) x = _
      change ((t • a i.succ : F) : E → ℝ) x = t • (a i.succ : F) x at h
      rw [h, h₁]
      unfold d
      rw [fderiv_fun_const_smul (hf.differentiable (by simp) x) t, smul_apply]

private theorem memLp_of_continuous {f : E → ℝ} (hf : Continuous f) : MemLp f 2 μ := by
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0 : E) 1).exists_isMaxOn
    ⟨0, by simp⟩ hf.norm.continuousOn
  apply (memLp_const (‖f z‖)).mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  exact hz (Metric.ball_subset_closedBall hx)

private theorem d_continuous {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    Continuous (d f i) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem scalar_mul_inner (a c : ℝ) : inner ℝ a c = c * a :=
  rfl

private theorem integral_mul_is_pairing (g : F) {f : E → ℝ} (hf : MemLp f 2 μ) :
    innerSL ℝ (hf.toLp f) g = ∫ x, g x * f x ∂μ := by
  change inner ℝ (hf.toLp f) g = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [scalar_mul_inner, hx]

private theorem continuous_test (j : Fin 5) {g : E → ℝ} (hg : Continuous g) :
    Continuous (fun a : A => ∫ x, (a j : F) x * g x ∂μ) := by
  let read : A →L[ℝ] ℝ := (innerSL ℝ ((memLp_of_continuous hg).toLp g)).comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 => F) j)
  have he : (fun a : A => ∫ x, (a j : F) x * g x ∂μ) = read :=
    funext fun a => (integral_mul_is_pairing (a j) (memLp_of_continuous hg)).symm
  rw [he]
  exact read.continuous

private theorem weak_closed : IsClosed Weak := by
  apply closure_subset_iff_isClosed.mp
  intro a ha φ hφ hφc hφs i
  let test : Set A := {z | (∫ x, (z i.succ : F) x * φ x ∂μ) =
    -(∫ x, (z 0 : F) x * d φ i x ∂μ)}
  have ht : IsClosed test := isClosed_eq (continuous_test i.succ hφ.continuous)
    (continuous_test 0 (d_continuous hφ i)).neg
  have hSub : Weak ⊆ test := fun _ hz => hz φ hφ hφc hφs i
  exact closure_minimal hSub ht ha

run_cmd recordBoundary "ACTUAL_L2_SMOOTH_CORE_AND_WEAK_CLOSED"

private theorem inner_basis (i j : Fin 4) :
    inner ℝ (b i) (b j) = if i = j then 1 else 0 := by
  have ho := (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal
  simpa only [EuclideanSpace.basisFun_apply, b, S4StereographicMetric.basis] using
    (orthonormal_iff_ite.mp ho i j)

private theorem derivative_integral_product_zero {f φ : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ B) (i : Fin 4) :
    (∫ x, d f i x * φ x + f x * d φ i x ∂μ) = 0 := by
  let g : E → ℝ := fun x => f x * φ x
  let W : E → E := fun x => g x • b i
  have hg : ContDiff ℝ ∞ g := hf.mul hφ
  have hW : ContDiff ℝ 1 W := (hg.smul contDiff_const).of_le (by simp)
  have hClaim : HasCompactSupport W := by
    apply HasCompactSupport.of_support_subset_isCompact hφc
    intro x hx
    apply subset_tsupport
    intro h
    exact hx (by simp [W, g, h])
  have hDiv (x : E) :
      (∑ j : Fin 4, inner ℝ (fderiv ℝ W x (b j)) (b j)) =
        d f i x * φ x + f x * d φ i x := by
    have hFW : fderiv ℝ W x = (fderiv ℝ g x).smulRight (b i) :=
      ((hg.differentiable (by simp) x).hasFDerivAt.smul_const (b i)).fderiv
    rw [hFW]
    simp only [ContinuousLinearMap.smulRight_apply, real_inner_smul_left, inner_basis, mul_ite,
      mul_one, mul_zero, Fintype.sum_ite_eq]
    unfold g d
    rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hZero := S4ChartCompactlySupportedDivergence.chart_integral_divergence_eq_zero_of_compactSupport
    W hW hClaim
  let s : E → ℝ := fun x => d f i x * φ x + f x * d φ i x
  have hRead : (fun x : E => ∑ j : Fin 4, inner ℝ (fderiv ℝ W x (b j)) (b j)) = s :=
    funext hDiv
  rw [hRead] at hZero
  change (∫ x in B, s x) = 0
  rw [← integral_indicator Metric.isOpen_ball.measurableSet]
  convert hZero using 1
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ B
  · exact Set.indicator_of_mem hx s
  · have hxs : x ∉ tsupport φ := fun hx' => hx (hφs hx')
    have hVan : φ =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxs] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hd : d φ i x = 0 := by
      unfold d
      rw [hVan.fderiv_eq, fderiv_fun_const]
      exact zero_apply _
    rw [Set.indicator_of_notMem hx]
    simp only [hd, hVan.eq_of_nhds, mul_zero, add_zero]

private theorem smooth_subset_weak : Smooth ⊆ Weak := by
  intro a ha φ hφ hφc hφs i
  obtain ⟨f,hf,hf0,hfd⟩ := ha
  have hI₁ : Integrable (fun x => d f i x * φ x) μ :=
    ((memLp_of_continuous (d_continuous hf i)).integrable_mul (memLp_of_continuous hφ.continuous))
  have hI₀ : Integrable (fun x => f x * d φ i x) μ :=
    ((memLp_of_continuous hf.continuous).integrable_mul (memLp_of_continuous (d_continuous hφ i)))
  have hSum := derivative_integral_product_zero hf hφ hφc hφs i
  rw [integral_add hI₁ hI₀] at hSum
  have hEq₁ : (∫ x, (a i.succ : F) x * φ x ∂μ) = ∫ x, d f i x * φ x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hfd i] with x hx
    rw [hx]
  have hEq₀ : (∫ x, (a 0 : F) x * d φ i x ∂μ) = ∫ x, f x * d φ i x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hf0] with x hx
    rw [hx]
  rw [hEq₁, hEq₀]
  exact eq_neg_of_add_eq_zero_left hSum

private def H : Submodule ℝ A := smoothSubmodule.topologicalClosure

private theorem h_carrier : (H : Set A) = closure Smooth := smoothSubmodule.topologicalClosure_coe

private theorem h_weak : (H : Set A) ⊆ Weak := h_carrier ▸ closure_minimal smooth_subset_weak weak_closed

private theorem weak_faithful {a c : A} (ha : a ∈ Weak) (hc : c ∈ Weak) (h0 : a 0 = c 0) :
    a = c := by
  apply PiLp.ext
  intro j
  refine Fin.cases h0 (fun i => ?_) j
  let f : F := a i.succ - c i.succ
  have hfInt : Integrable f μ := (Lp.memLp f).integrable (by norm_num)
  have hLoc : LocallyIntegrableOn f B μ := hfInt.integrableOn.locallyIntegrableOn
  have hZero : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
      (∫ x, φ x • f x ∂μ) = 0 := by
    intro φ hφ hφc hφs
    have hI₁ : Integrable (fun x => (a i.succ : F) x * φ x) μ :=
      (Lp.memLp (a i.succ)).integrable_mul (memLp_of_continuous hφ.continuous)
    have hI₂ : Integrable (fun x => (c i.succ : F) x * φ x) μ :=
      (Lp.memLp (c i.succ)).integrable_mul (memLp_of_continuous hφ.continuous)
    have hEq : (∫ x, φ x • f x ∂μ) = ∫ x, (a i.succ : F) x * φ x - (c i.succ : F) x * φ x ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (a i.succ) (c i.succ)] with x hx
      change f x = (a i.succ : F) x - (c i.succ : F) x at hx
      rw [hx, smul_eq_mul]
      ring
    have h₁ := ha φ hφ hφc hφs i
    have h₂ := hc φ hφ hφc hφs i
    rw [hEq, integral_sub hI₁ hI₂, h₁, h₂, h0, sub_self]
  have hae := Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLoc hZero
  have hf0 : f = 0 := by
    apply Lp.ext
    filter_upwards [hae, ae_restrict_mem Metric.isOpen_ball.measurableSet, zero_read] with x hx hb hz
    exact (hx hb).trans hz.symm
  exact sub_eq_zero.mp hf0

run_cmd recordBoundary "ACTUAL_COMPACT_DIVERGENCE_AND_WEAK_UNIQUENESS"

private def one : F := (memLp_const (1 : ℝ)).toLp (fun _ => 1)

private def constantJet : A := PiLp.single 2 (0 : Fin 5) one

private def constantAmbient : ℝ →L[ℝ] A :=
  ContinuousLinearMap.toSpanSingleton ℝ constantJet

private theorem constant_zero_read (t : ℝ) : ((constantAmbient t 0 : F) : E → ℝ) =ᵐ[μ] (fun _ => t) := by
  change ((t • constantJet) 0 : F) =ᵐ[μ] (fun _ => t)
  rw [PiLp.smul_apply, constantJet, PiLp.single_eq_same]
  filter_upwards [Lp.coeFn_smul t one, (memLp_const (1 : ℝ) (μ := μ) (p := 2)).coeFn_toLp] with x hx hy
  change (t • one : F) x = t • one x at hx
  change one x = 1 at hy
  rw [hx, hy, smul_eq_mul, mul_one]

private theorem constant_deriv_read (t : ℝ) (i : Fin 4) : constantAmbient t i.succ = 0 := by
  change (t • constantJet) i.succ = 0
  have h : constantJet i.succ = 0 :=
    PiLp.single_eq_of_ne 2 (β := fun _ : Fin 5 => F) (Fin.succ_ne_zero i) one
  rw [PiLp.smul_apply, h, smul_zero]

private theorem constant_smooth (t : ℝ) : constantAmbient t ∈ Smooth := by
  refine ⟨fun _ => t,contDiff_const,constant_zero_read t,fun i => ?_⟩
  rw [constant_deriv_read, d_const]
  exact zero_read

private def constant : ℝ →L[ℝ] H :=
  constantAmbient.codRestrict H fun t => by
    change constantAmbient t ∈ (H : Set A)
    rw [h_carrier]
    exact subset_closure (constant_smooth t)

private def avgAmbient : A →L[ℝ] ℝ :=
  V⁻¹ • (innerSL ℝ one).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 => F) 0)

private theorem avgAmbient_read (a : A) : avgAmbient a = (∫ x, (a 0 : F) x ∂μ) / V := by
  change V⁻¹ * innerSL ℝ one (a 0) = _
  rw [show innerSL ℝ one (a 0) = ∫ x, (a 0 : F) x * 1 ∂μ from
    integral_mul_is_pairing (a 0) (memLp_const (1 : ℝ))]
  simp only [mul_one, div_eq_inv_mul]

private def avg : H →L[ℝ] ℝ := avgAmbient.comp H.subtypeL

private theorem avg_constant (t : ℝ) : avg (constant t) = t := by
  change avgAmbient (constantAmbient t) = t
  rw [avgAmbient_read, integral_congr_ae (constant_zero_read t), integral_const]
  change (V * t) / V = t
  exact mul_div_cancel_left₀ t unitBall_mass.1.ne'

private theorem lp_norm_sq (f : F) : ‖f‖ ^ 2 = ∫ x, (f x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change inner ℝ (f x) (f x) = (f x)^2
    rw [scalar_mul_inner, pow_two]

private theorem smooth_poincare {a : A} (ha : a ∈ Smooth) :
    ‖(a - constantAmbient (avgAmbient a)) 0‖ ^ 2 ≤
      64 * ∑ i : Fin 4, ‖a i.succ‖ ^ 2 := by
  obtain ⟨f,hf,hf0,hfd⟩ := ha
  let m := (∫ x, f x ∂μ) / V
  have hm : avgAmbient a = m := by
    rw [avgAmbient_read, integral_congr_ae hf0]
  have h₀ : ‖(a - constantAmbient (avgAmbient a)) 0‖ ^ 2 =
      ∫ x, (f x - m)^2 ∂μ := by
    rw [lp_norm_sq, PiLp.sub_apply, hm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (a 0) (constantAmbient m 0), hf0, constant_zero_read m] with x hx hx₁ hx₂
    change (a 0 - constantAmbient m 0 : F) x = (a 0 : F) x - (constantAmbient m 0 : F) x at hx
    rw [hx, hx₁, hx₂]
  have hD (i : Fin 4) : ‖a i.succ‖ ^ 2 = ∫ x, (d f i x)^2 ∂μ := by
    rw [lp_norm_sq]
    apply integral_congr_ae
    filter_upwards [hfd i] with x hx
    rw [hx]
  have hSum : (∑ i : Fin 4, ‖a i.succ‖ ^ 2) = ∫ x, ∑ i : Fin 4, (d f i x)^2 ∂μ := by
    simp_rw [hD]
    symm
    exact integral_finsetSum Finset.univ
      (fun i _ => (memLp_of_continuous (d_continuous hf i)).integrable_sq)
  rw [h₀, hSum]
  have hP := OriginalUnitBallScalarMeanSatisfiesSobolevPoincare.the_actual_unit_ball_mean_controls_the_same_scalar_by_its_gradient
  exact (hP.2.2 Set.univ isOpen_univ (subset_univ K) f (hf.of_le (by simp)).contDiffOn).2.2.2.2

private theorem closed_poincare (a : H) :
    ‖(a - constant (avg a)).val 0‖ ^ 2 ≤ 64 * ∑ i : Fin 4, ‖a.val i.succ‖ ^ 2 := by
  let good : Set A := {z | ‖(z - constantAmbient (avgAmbient z)) 0‖ ^ 2 ≤
    64 * ∑ i : Fin 4, ‖z i.succ‖ ^ 2}
  have hLeft : Continuous (fun z : A => ‖(z - constantAmbient (avgAmbient z)) 0‖ ^ 2) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 => F) 0).continuous.comp
      (continuous_id.sub (constantAmbient.continuous.comp avgAmbient.continuous))).norm.pow 2
  have hRight : Continuous (fun z : A => (64 : ℝ) * ∑ i : Fin 4, ‖z i.succ‖ ^ 2) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 => F) i.succ).continuous.norm.pow 2)
  have hClosed : IsClosed good := isClosed_le hLeft hRight
  have ha : a.val ∈ closure Smooth := h_carrier ▸ a.property
  exact closure_minimal (fun _ hz => smooth_poincare hz) hClosed ha

private theorem mean_zero_coercive (a : H) (ha : avg a = 0) :
    ‖a‖ ^ 2 ≤ 65 * ∑ i : Fin 4, ‖a.val i.succ‖ ^ 2 := by
  have hP := closed_poincare a
  rw [ha, map_zero, sub_zero] at hP
  change ‖a.val‖ ^ 2 ≤ _
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  linarith

run_cmd recordBoundary "ACTUAL_AVERAGE_AND_CLOSED_POINCARE"

theorem the_original_unit_ball_smooth_core_has_its_complete_mean_zero_H1 :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let μ := (volume : Measure E4).restrict B;
  let b := S4StereographicMetric.basis;
  let V := (μ Set.univ).toReal;
  let F := Lp ℝ 2 μ;
  let A := PiLp 2 (fun _ : Fin 5 => F);
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let Smooth : Set A := {a | ∃ f : E4 → ℝ, ContDiff ℝ ∞ f ∧
    ((a 0 : F) : E4 → ℝ) =ᵐ[μ] f ∧
    ∀ i : Fin 4, ((a i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i};
  let Weak : Set A := {a | ∀ φ : E4 → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
    ∀ i : Fin 4, (∫ x : E4, (a i.succ : F) x * φ x ∂μ) =
      -(∫ x : E4, (a 0 : F) x * d φ i x ∂μ)};
  0 < V ∧ μ Set.univ < ⊤ ∧
  ∃ H : Submodule ℝ A,
    (H : Set A) = closure Smooth ∧ IsClosed (H : Set A) ∧ (H : Set A) ⊆ Weak ∧
    (∀ a c : H, (a.val 0 : F) = c.val 0 → a = c) ∧
    ∃ (avg : H →L[ℝ] ℝ) (constant : ℝ →L[ℝ] H),
      (∀ t : ℝ, (((constant t).val 0 : F) : E4 → ℝ) =ᵐ[μ] (fun _ => t)) ∧
      (∀ (t : ℝ) (i : Fin 4), (constant t).val i.succ = 0) ∧
      (∀ t : ℝ, avg (constant t) = t) ∧
      ∀ a : H,
        avg a = (∫ x : E4, (a.val 0 : F) x ∂μ) / V ∧
        ‖(a - constant (avg a)).val 0‖ ^ 2 ≤
          64 * ∑ i : Fin 4, ‖a.val i.succ‖ ^ 2 ∧
        (avg a = 0 → ‖a‖ ^ 2 ≤ 65 * ∑ i : Fin 4, ‖a.val i.succ‖ ^ 2) := by
  refine ⟨unitBall_mass.1,unitBall_mass.2,H,h_carrier,smoothSubmodule.isClosed_topologicalClosure,
    h_weak,?_,avg,constant,constant_zero_read,constant_deriv_read,avg_constant,?_⟩
  · intro a c h
    exact Subtype.ext (weak_faithful (h_weak a.property) (h_weak c.property) h)
  · exact fun a => ⟨avgAmbient_read a.val,closed_poincare a,mean_zero_coercive a⟩

run_cmd recordBoundary "ACTUAL_PUBLIC_DIVISION_AND_MEAN_ZERO_H1"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallScalarWeakCoreHasItsCompleteMeanZeroH1
