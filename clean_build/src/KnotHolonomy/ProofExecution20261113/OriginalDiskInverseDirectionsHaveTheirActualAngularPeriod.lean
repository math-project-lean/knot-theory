import KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod
import KnotHolonomy.Topology.CircleFundamentalGroup
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
open Set Function Filter Manifold Topology MeasureTheory
open scoped Topology ContDiff Manifold unitInterval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Topology.CircleFundamentalGroup (positiveLoop)
open KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskInverseDirectionsHaveTheirActualAngularPeriod

private theorem integrate_log_lift (f L : ℝ → ℂ)
    (hf : ContDiff ℝ ∞ f) (hn : ∀ a, f a ≠ 0) (hc : Continuous L)
    (he : ∀ a ∈ Icc 0 (2*Real.pi), Complex.exp (L a) = f a) :
    (∫ a in (0 : ℝ)..(2*Real.pi), angularRate f a) = (L (2*Real.pi)).im - (L 0).im := by
  have hrate : Continuous (angularRate f) :=
    Complex.continuous_im.comp ((hf.continuous.inv₀ hn).mul (hf.continuous_deriv (by simp)))
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity)
    (Complex.continuous_im.comp hc).continuousOn ?_ (hrate.intervalIntegrable _ _)
  intro x hx
  have eq : L =ᶠ[𝓝 x] fun y => L x + Complex.log (f y / f x) := by
    have hstrip : ∀ᶠ y in 𝓝 x, (L y - L x).im ∈ Ioo (-Real.pi) Real.pi := by
      have ht := (Complex.continuous_im.comp (hc.sub (continuous_const (y := L x)))).tendsto x
      exact ht.eventually (isOpen_Ioo.mem_nhds (by simp [Real.pi_pos]))
    filter_upwards [hstrip, isOpen_Ioo.mem_nhds hx] with y hy hy'
    have hlog := Complex.log_exp hy.1 hy.2.le
    rw [Complex.exp_sub,he y (Ioo_subset_Icc_self hy'),he x (Ioo_subset_Icc_self hx)] at hlog
    rw [hlog, add_sub_cancel]
  have hq := (hf.differentiable (by simp) x).hasDerivAt.div_const (f x)
  have hs : f x / f x ∈ Complex.slitPlane := by simp [div_self (hn x),Complex.mem_slitPlane_iff]
  have hL : HasDerivAt L ((f x)⁻¹ * deriv f x) x := by
    apply HasDerivAt.congr_of_eventuallyEq _ eq
    have h := (hq.clog_real hs).const_add (L x)
    simpa [hn x,div_eq_mul_inv,mul_comm] using h
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hL

private theorem closed_log_ratio (A : ℝ → E2 →L[ℝ] ℂ) (v w : E2)
    (hinj : ∀ x, Injective (A x)) (hA : ∀ u, Continuous (fun x => A x u))
    (hend : A (2*Real.pi) = A 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ B : ℝ → ℂ, Continuous B ∧ B (2*Real.pi) = B 0 ∧
      ∀ x, A x v * Complex.exp (B x) = A x w := by
  let R := fun t => A t w / A t v
  have nv (x : ℝ) : A x v ≠ 0 := fun h => hv (hinj x (h.trans (map_zero _).symm))
  have nw (x : ℝ) : A x w ≠ 0 := fun h => hw (hinj x (h.trans (map_zero _).symm))
  have mul (x : ℝ) : A x v * R x = A x w := mul_div_cancel₀ _ (nv x)
  refine ⟨fun x => Complex.log (R x),?_,by simp [R,hend],fun x => ?_⟩
  · by_cases h : ∃ t, (R t).im = 0
    · obtain ⟨t,ht⟩ := h
      have hr : ((R t).re : ℂ) = R t := Complex.ext rfl ht.symm
      have hcol : (R t).re • v = w := by
        apply hinj t
        rw [map_smul,Complex.real_smul,hr,mul_comm,mul]
      have eq : R = fun _ => R t := by
        funext x
        apply mul_left_cancel₀ (nv x)
        rw [mul,← hr, mul_comm,← Complex.real_smul,← map_smul,hcol]
      rw [eq]
      exact continuous_const
    · push Not at h
      exact ((hA w).div (hA v) nv).clog (fun x => Complex.mem_slitPlane_iff.mpr (Or.inr (h x)))
  · rw [Complex.exp_log (div_ne_zero (nw x) (nv x))]
    exact mul x

private theorem phase_parameter (θ : C(unitInterval,ℝ)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ t : unitInterval, g (2*Real.pi*t.val) = θ t := by
  let k := fun a : ℝ => projIcc (0:ℝ) 1 zero_le_one (a/(2*Real.pi))
  refine ⟨fun a => θ (k a),θ.continuous.comp (continuous_projIcc.comp
    (continuous_id.div_const _)),fun t => ?_⟩
  dsimp only [k]
  rw [mul_div_cancel_left₀ _ (by positivity : (2:ℝ)*Real.pi ≠ 0),
    projIcc_of_mem _ t.property]


theorem the_same_inverse_directions_have_their_actual_angular_period :
  ∀ (Q : Circle → E2 →L[ℝ] E2) (v : E2) (p : C(Circle,Circle)) (j : ℤ)
      (θ : C(unitInterval,ℝ)),
    ContMDiff (𝓡 1) 𝓘(ℝ,E2 →L[ℝ] E2) ∞ Q →
    (∀ z : Circle, Bijective (Q z)) →
    v ≠ 0 → p 1 = 1 → θ 0 = 0 → θ 1 = j • (2 * Real.pi) →
    (∀ t : unitInterval, Circle.exp (θ t) = p (positiveLoop t)) →
    (∀ z : Circle, circlePoint (p z) = ‖(Q z).inverse v‖⁻¹ • (Q z).inverse v) →
    ∀ w : E2, w ≠ 0 →
      (∫ a in (0 : ℝ)..(2 * Real.pi), angularRate
        (fun t => Complex.orthonormalBasisOneI.repr.symm ((Q (Circle.exp t)).inverse w)) a) =
          2 * Real.pi * (j : ℝ) := by
  intro Q v p j θ hQS hQ hv _hp hθ0 hθ1 hθ hphase w hw
  let E := Complex.orthonormalBasisOneI.repr.symm
  let R := fun a : ℝ => Q (Circle.exp a)
  let e := fun a => (LinearEquiv.ofBijective (R a).toLinearMap (hQ (Circle.exp a))).toContinuousLinearEquiv
  let A := fun a : ℝ => E.toContinuousLinearEquiv.toContinuousLinearMap.comp (R a).inverse
  have hr : ContDiff ℝ ∞ R := contMDiff_iff_contDiff.mp (hQS.comp contMDiff_circleExp)
  have hr' : ContDiff ℝ ∞ (fun a => (R a).inverse) := by
    rw [contDiff_iff_contDiffAt]
    intro a
    exact (contDiffAt_map_inverse (e a)).comp a (hr.contDiffAt)
  have hs (u : E2) : ContDiff ℝ ∞ (fun a => A a u) :=
    E.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp (hr'.clm_apply contDiff_const)
  have hi (a : ℝ) : Injective (A a) := by
    have inv : (R a).inverse = (e a).symm.toContinuousLinearMap :=
      ContinuousLinearMap.inverse_equiv (e a)
    unfold A
    rw [inv]
    exact E.injective.comp (e a).symm.injective
  have hn (a : ℝ) (u : E2) (hu : u ≠ 0) : A a u ≠ 0 :=
    fun h => hu (hi a (h.trans (map_zero _).symm))
  obtain ⟨B,hB,hend,hprod⟩ :=
    closed_log_ratio A v w hi (fun u => (hs u).continuous) (by simp [A,R]) hv hw
  obtain ⟨g,hg,hpar⟩ := phase_parameter θ
  have zero : g 0 = 0 := by simpa using (hpar 0).trans hθ0
  have one : g (2*Real.pi) = j • (2*Real.pi) := by simpa using (hpar 1).trans hθ1
  have phase (x : ℝ) (hx : x ∈ Icc 0 (2*Real.pi)) : Circle.exp (g x) = p (Circle.exp x) := by
    have hpos : 0 < 2 * Real.pi := by positivity
    let t : unitInterval := ⟨x / (2*Real.pi),div_nonneg hx.1 hpos.le,(div_le_one hpos).mpr hx.2⟩
    have ht : 2 * Real.pi * t.val = x := mul_div_cancel₀ _ hpos.ne'
    have h := (congrArg Circle.exp (hpar t)).trans (hθ t)
    change Circle.exp (g (2*Real.pi*t.val)) = p (Circle.exp (2*Real.pi*t.val)) at h
    rwa [ht] at h
  let L := fun a : ℝ => (Real.log ‖A a v‖ : ℂ) + (g a : ℂ) * Complex.I + B a
  have cont : Continuous L :=
    ((Complex.continuous_ofReal.comp ((hs v).continuous.norm.log
      (fun a => norm_ne_zero_iff.mpr (hn a v hv)))).add
        ((Complex.continuous_ofReal.comp hg).mul continuous_const)).add hB
  have lift (x : ℝ) (hx : x ∈ Icc 0 (2*Real.pi)) : Complex.exp (L x) = A x w := by
    have he : (Circle.exp (g x) : ℂ) = ‖A x v‖⁻¹ • A x v := by
      rw [phase x hx]
      have h := congrArg E (hphase (Circle.exp x))
      rw [map_smul] at h
      change E (E.symm _) = _ at h
      rw [E.apply_symm_apply] at h
      change _ = ‖E ((R x).inverse v)‖⁻¹ • E ((R x).inverse v)
      rw [E.norm_map]
      exact h
    dsimp only [L]
    rw [Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (norm_pos_iff.mpr (hn x v hv)), ← Circle.coe_exp, he,
      ← Complex.real_smul, smul_inv_smul₀ (norm_ne_zero_iff.mpr (hn x v hv)),hprod]
  refine (integrate_log_lift (fun a => A a w) L (hs w) (fun a => hn a w hw) cont lift).trans ?_
  simp only [L,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,
    zero,one,hend,zsmul_eq_mul]
  ring

private theorem checkedExpected :
  ∀ (Q : Circle → E2 →L[ℝ] E2) (v : E2) (p : C(Circle,Circle)) (j : ℤ)
      (θ : C(unitInterval,ℝ)),
    ContMDiff (𝓡 1) 𝓘(ℝ,E2 →L[ℝ] E2) ∞ Q →
    (∀ z : Circle, Bijective (Q z)) →
    v ≠ 0 → p 1 = 1 → θ 0 = 0 → θ 1 = j • (2 * Real.pi) →
    (∀ t : unitInterval, Circle.exp (θ t) = p (positiveLoop t)) →
    (∀ z : Circle, circlePoint (p z) = ‖(Q z).inverse v‖⁻¹ • (Q z).inverse v) →
    ∀ w : E2, w ≠ 0 →
      (∫ a in (0 : ℝ)..(2 * Real.pi), angularRate
        (fun t => Complex.orthonormalBasisOneI.repr.symm ((Q (Circle.exp t)).inverse w)) a) =
          2 * Real.pi * (j : ℝ) := the_same_inverse_directions_have_their_actual_angular_period

end KnotHolonomy.ProofExecution20261113.OriginalDiskInverseDirectionsHaveTheirActualAngularPeriod
