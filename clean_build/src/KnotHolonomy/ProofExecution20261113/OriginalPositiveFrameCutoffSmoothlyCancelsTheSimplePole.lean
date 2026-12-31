import KnotHolonomy.ProofExecution20261113.OriginalSmallCircleFrameChangesHaveTheirActualSignedPeriod
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Topology ContDiff ComplexConjugate
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveFrameCutoffSmoothlyCancelsTheSimplePole

open private complex_parts from KnotHolonomy.ProofExecution20261113.OriginalSmallCircleFrameChangesHaveTheirActualSignedPeriod

private theorem recover (T : ℂ →L[ℝ] ℂ) (a b : ℂ)
    (h : ∀ z : ℂ, T z = a * z + b * conj z) :
    (T 1 - Complex.I * T Complex.I) / 2 = a ∧
    (T 1 + Complex.I * T Complex.I) / 2 = b := by
  have he : Complex.I * T Complex.I = -a + b := by
    rw [h,Complex.conj_I]
    linear_combination (a-b) * Complex.I_sq
  rw [he,h,map_one]
  constructor <;> ring

private theorem components (T : ℂ →L[ℝ] ℂ) :
    let a := (T 1 - Complex.I * T Complex.I) / 2
    let b := (T 1 + Complex.I * T Complex.I) / 2
    T.det = ‖a‖ ^ 2 - ‖b‖ ^ 2 ∧ ∀ z : ℂ, T z = a * z + b * conj z := by
  obtain ⟨a,b,hd,he⟩ := complex_parts T
  obtain ⟨ha,hb⟩ := recover T a b he
  dsimp only
  rw [ha,hb]
  exact ⟨hd,he⟩

private theorem positive_modified (T : ℂ →L[ℝ] ℂ) (a b : ℂ) (q : ℝ)
    (hT : ∀ w, T w = a * w + (q : ℂ) * b * conj w)
    (hq : q ∈ Icc (0 : ℝ) 1) (hab : ‖b‖ < ‖a‖) :
    0 < T.det ∧ T.IsInvertible := by
  obtain ⟨ha,hb⟩ := recover T a ((q : ℂ) * b) hT
  have hd := (components T).1
  rw [ha,hb] at hd
  have hle : ‖(q : ℂ) * b‖ ≤ ‖b‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq.1]
    exact mul_le_of_le_one_left (norm_nonneg b) hq.2
  have hp : 0 < T.det := by
    rw [hd]
    exact sub_pos.mpr (pow_lt_pow_left₀ (hle.trans_lt hab) (norm_nonneg _) (by decide))
  have hunit : IsUnit (LinearMap.det T.toLinearMap) := isUnit_iff_ne_zero.mpr hp.ne'
  refine ⟨hp,(LinearMap.equivOfIsUnitDet hunit).toContinuousLinearEquiv,?_⟩
  ext v
  exact LinearMap.equivOfIsUnitDet_apply hunit v

private theorem pole_identity (T : ℂ →L[ℝ] ℂ) (a b f u : ℂ)
    (hT : ∀ w, T w = a * w + b * conj w) (hu : u ≠ 0) :
    a * f + b * (u / conj u) * conj f = u * T (u⁻¹ * f) := by
  have hn : conj u ≠ 0 := by simpa using hu
  rw [hT,map_mul,map_inv₀]
  field_simp

private theorem make_cutoff (r : ℝ) (hr : 0 < r) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ u, χ u ∈ Icc (0 : ℝ) 1) ∧
      (∀ u, ‖u‖ ≤ r / 2 → χ u = 0) ∧ (∀ u, r ≤ ‖u‖ → χ u = 1) := by
  let q : ContDiffBump (0 : ℂ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun u => 1 - q u,contDiff_const.sub q.contDiff,?_,?_,?_⟩
  · intro u
    exact ⟨sub_nonneg.mpr q.le_one,sub_le_self _ q.nonneg⟩
  · intro u hu
    have h : q u = 1 := q.one_of_mem_closedBall (Metric.mem_closedBall.mpr
      (by rw [dist_zero_right]; exact hu))
    exact sub_eq_zero.mpr h.symm
  · intro u hu
    have h : q u = 0 := q.zero_of_le_dist (by rw [dist_zero_right]; exact hu)
    change 1 - q u = 1
    rw [h,sub_zero]


theorem a_positive_real_frame_can_be_cut_off_to_cancel_the_simple_pole :
  ∀ (R : ℝ), 0 < R → ∀ (B : ℂ → ℂ →L[ℝ] ℂ) (f : ℂ → ℂ),
    (∀ᶠ u in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ B u) →
    (∀ᶠ u in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ f u) →
    0 < (B 0).det → f 0 ≠ 0 →
    let a := fun u => (B u 1 - Complex.I * B u Complex.I) / 2
    let b := fun u => (B u 1 + Complex.I * B u Complex.I) / 2
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧ ∀ r : ℝ, 0 < r → r < ρ →
    ∃ (χ : ℂ → ℝ) (C : ℂ → ℂ →L[ℝ] ℂ) (W : ℂ → ℂ),
      ContDiff ℝ ∞ χ ∧ (∀ u, χ u ∈ Icc (0 : ℝ) 1) ∧
      (∀ u, ‖u‖ ≤ r / 2 → χ u = 0) ∧ (∀ u, r ≤ ‖u‖ → χ u = 1) ∧
      (∀ u w, B u w = a u * w + b u * conj w) ∧
      (∀ u w, C u w = a u * w + (χ u : ℂ) * b u * conj w) ∧
      (∀ u, W u = a u * f u + (χ u : ℂ) * b u * (u / conj u) * conj (f u)) ∧
      (∀ u, ‖u‖ ≤ r / 2 → (∀ w, C u w = a u * w) ∧ W u = a u * f u) ∧
      (∀ u, u ≠ 0 → W u = u * C u (u⁻¹ * f u)) ∧
      (∀ u, r ≤ ‖u‖ → C u = B u ∧ W u = u * B u (u⁻¹ * f u)) ∧
      (∀ u, 0 < (B u).det → 0 < (C u).det ∧ (C u).IsInvertible) ∧
      ∀ u, ‖u‖ < ρ → ContDiffAt ℝ ∞ B u ∧ ContDiffAt ℝ ∞ f u ∧
        0 < (B u).det ∧ ‖b u‖ < ‖a u‖ ∧ f u ≠ 0 ∧
        ContDiffAt ℝ ∞ C u ∧ 0 < (C u).det ∧ (C u).IsInvertible ∧
        ContDiffAt ℝ ∞ W u ∧ W u ≠ 0 := by
  intro R hR B f hB hf hd hn a b
  have hp (u : ℂ) : (B u).det = ‖a u‖ ^ 2 - ‖b u‖ ^ 2 := (components (B u)).1
  have hform (u w : ℂ) : B u w = a u * w + b u * conj w := (components (B u)).2 w
  have hab (u : ℂ) (hu : 0 < (B u).det) : ‖b u‖ < ‖a u‖ := by
    rw [hp] at hu
    nlinarith [norm_nonneg (a u),norm_nonneg (b u)]
  have hs (u : ℂ) (hu : ContDiffAt ℝ ∞ B u) :
      ContDiffAt ℝ ∞ a u ∧ ContDiffAt ℝ ∞ b u := by
    have h₁ : ContDiffAt ℝ ∞ (fun v => B v 1) u := hu.clm_apply contDiffAt_const
    have h₂ : ContDiffAt ℝ ∞ (fun v => Complex.I * B v Complex.I) u :=
      contDiffAt_const.mul (hu.clm_apply contDiffAt_const)
    exact ⟨(h₁.sub h₂).div_const _,(h₁.add h₂).div_const _⟩
  obtain ⟨ha,hb⟩ := hs 0 hB.self_of_nhds
  have hc : ContinuousAt (fun u => ‖a u‖ ^ 2 - ‖b u‖ ^ 2) 0 :=
    (ha.continuousAt.norm.pow 2).sub (hb.continuousAt.norm.pow 2)
  have hev : ∀ᶠ u in 𝓝 (0 : ℂ), 0 < (B u).det := by
    simp only [hp]
    exact hc.eventually (lt_mem_nhds (by dsimp only; rw [← hp]; exact hd))
  have hne : ∀ᶠ u in 𝓝 (0 : ℂ), f u ≠ 0 := hf.self_of_nhds.continuousAt.eventually_ne hn
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hB.and (hf.and (hev.and hne)))
  let ρ := min ε (R/2)
  refine ⟨ρ,lt_min hε (half_pos hR),(min_le_right _ _).trans_lt (half_lt_self hR),?_⟩
  intro r hr _hrρ
  obtain ⟨χ,hχ,hq,hzero,hone⟩ := make_cutoff r hr
  let C := fun u => a u • ContinuousLinearMap.id ℝ ℂ +
    ((χ u : ℂ) * b u) • Complex.conjCLE.toContinuousLinearMap
  let W := fun u => a u * f u + (χ u : ℂ) * b u * (u / conj u) * conj (f u)
  have hC (u w : ℂ) : C u w = a u * w + (χ u : ℂ) * b u * conj w := rfl
  have hcore (u : ℂ) (hu : ‖u‖ ≤ r/2) :
      (∀ w, C u w = a u * w) ∧ W u = a u * f u := by
    simp [hC,W,hzero u hu]
  have hW (u : ℂ) (hu : u ≠ 0) : W u = u * C u (u⁻¹ * f u) :=
    pole_identity (C u) (a u) ((χ u : ℂ) * b u) (f u) u (hC u) hu
  have hpos (u : ℂ) (hu : 0 < (B u).det) : 0 < (C u).det ∧ (C u).IsInvertible :=
    positive_modified (C u) (a u) (b u) (χ u) (hC u) (hq u) (hab u hu)
  refine ⟨χ,C,W,hχ,hq,hzero,hone,hform,hC,fun _ => rfl,hcore,hW,?_,hpos,?_⟩
  · intro u hu
    have he : C u = B u := by
      apply ContinuousLinearMap.ext
      intro w
      rw [hC,hform,hone u hu,Complex.ofReal_one,one_mul]
    exact ⟨he,by rw [hW u (norm_pos_iff.mp (hr.trans_le hu)),he]⟩
  intro u hu
  obtain ⟨hsB,hsf,hdB,hnf⟩ := hball (Metric.mem_ball.mpr (by
    rw [dist_zero_right]; exact hu.trans_le (min_le_left _ _)))
  obtain ⟨hsa,hsb⟩ := hs u hsB
  obtain ⟨hdet,hInv⟩ := hpos u hdB
  have hsc : ContDiffAt ℝ ∞ (fun v => (χ v : ℂ)) u :=
    (Complex.ofRealCLM.contDiff.comp hχ).contDiffAt
  have hsC : ContDiffAt ℝ ∞ C u :=
    (hsa.smul contDiffAt_const).add ((hsc.mul hsb).smul contDiffAt_const)
  refine ⟨hsB,hsf,hdB,hab u hdB,hnf,hsC,hdet,hInv,?_⟩
  by_cases hz : u = 0
  · subst u
    have hEq : W =ᶠ[𝓝 0] (fun v => a v * f v) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (half_pos hr)] with v hv
      exact (hcore v (by simpa [Metric.mem_ball] using (Metric.mem_ball.mp hv).le)).2
    have hna : a 0 ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt (hab 0 hdB))
    exact ⟨(hsa.mul hsf).congr_of_eventuallyEq hEq,
      hEq.eq_of_nhds.symm ▸ mul_ne_zero hna hnf⟩
  · have hEq : W =ᶠ[𝓝 u] (fun v => v * C v (v⁻¹ * f v)) := by
      filter_upwards [eventually_ne_nhds hz] with v hv
      exact hW v hv
    have hi : ContDiffAt ℝ ∞ (fun v : ℂ => v⁻¹) u := contDiffAt_id.inv hz
    refine ⟨(contDiffAt_id.mul (hsC.clm_apply (hi.mul hsf))).congr_of_eventuallyEq hEq,?_⟩
    rw [hW u hz]
    apply mul_ne_zero hz
    intro h
    have he := hInv.inverse_apply_eq.mpr h.symm
    rw [map_zero] at he
    exact mul_ne_zero (inv_ne_zero hz) hnf he.symm

private theorem checkedExpected :
  ∀ (R : ℝ), 0 < R → ∀ (B : ℂ → ℂ →L[ℝ] ℂ) (f : ℂ → ℂ),
    (∀ᶠ u in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ B u) →
    (∀ᶠ u in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ f u) →
    0 < (B 0).det → f 0 ≠ 0 →
    let a := fun u => (B u 1 - Complex.I * B u Complex.I) / 2
    let b := fun u => (B u 1 + Complex.I * B u Complex.I) / 2
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧ ∀ r : ℝ, 0 < r → r < ρ →
    ∃ (χ : ℂ → ℝ) (C : ℂ → ℂ →L[ℝ] ℂ) (W : ℂ → ℂ),
      ContDiff ℝ ∞ χ ∧ (∀ u, χ u ∈ Icc (0 : ℝ) 1) ∧
      (∀ u, ‖u‖ ≤ r / 2 → χ u = 0) ∧ (∀ u, r ≤ ‖u‖ → χ u = 1) ∧
      (∀ u w, B u w = a u * w + b u * conj w) ∧
      (∀ u w, C u w = a u * w + (χ u : ℂ) * b u * conj w) ∧
      (∀ u, W u = a u * f u + (χ u : ℂ) * b u * (u / conj u) * conj (f u)) ∧
      (∀ u, ‖u‖ ≤ r / 2 → (∀ w, C u w = a u * w) ∧ W u = a u * f u) ∧
      (∀ u, u ≠ 0 → W u = u * C u (u⁻¹ * f u)) ∧
      (∀ u, r ≤ ‖u‖ → C u = B u ∧ W u = u * B u (u⁻¹ * f u)) ∧
      (∀ u, 0 < (B u).det → 0 < (C u).det ∧ (C u).IsInvertible) ∧
      ∀ u, ‖u‖ < ρ → ContDiffAt ℝ ∞ B u ∧ ContDiffAt ℝ ∞ f u ∧
        0 < (B u).det ∧ ‖b u‖ < ‖a u‖ ∧ f u ≠ 0 ∧
        ContDiffAt ℝ ∞ C u ∧ 0 < (C u).det ∧ (C u).IsInvertible ∧
        ContDiffAt ℝ ∞ W u ∧ W u ≠ 0 := a_positive_real_frame_can_be_cut_off_to_cancel_the_simple_pole

end KnotHolonomy.ProofExecution20261113.OriginalPositiveFrameCutoffSmoothlyCancelsTheSimplePole
