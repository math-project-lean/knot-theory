import Lean
import KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
Conditional local Sobolev rigidity for the unchanged Euclidean/HilbertSU2 model.
Draft proof bodies are complete at ordinary-mathematical level, but compiled
Parent private-name bindings and all actual Lean elaboration remain UNKNOWN.
No claim is made about the original global class assignment or Phi endpoint.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2000000
open Set MeasureTheory Metric Filter Function
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace Convolution Interval
open KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive

namespace KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitiveRigidity

/-- Fixed syntax references to seven immutable, already-compiled Parent constants. -/
macro "weakLocalCompiled%" n:ident : term => do
  let fullUserFQN : Lean.Name ← match n.getId.eraseMacroScopes with
    | `mollifierKernel =>
        pure `KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive.mollifierKernel
    | `mollifiedCoefficient =>
        pure `KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive.mollifiedCoefficient
    | `zeroExtend =>
        pure `KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive.zeroExtend
    | `mollifiedCoefficient_contDiff =>
        pure `KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive.mollifiedCoefficient_contDiff
    | `curl_shiftedKernel_test =>
        pure `KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive.curl_shiftedKernel_test
    | `curl_inner_mollifiedDerivative =>
        pure `KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive.curl_inner_mollifiedDerivative
    | `mollifiedCoefficient_strongL2 =>
        pure `KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive.mollifiedCoefficient_strongL2
    | _ => Lean.Macro.throwErrorAt n "Only the seven fixed WeakLocal Parent names are permitted"
  pure <| Lean.mkCIdent (Lean.mkPrivateNameCore
    `KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive fullUserFQN)

local notation "mollifierKernel" => (weakLocalCompiled% mollifierKernel)
local notation "mollifiedCoefficient" => (weakLocalCompiled% mollifiedCoefficient)
local notation "zeroExtend" => (weakLocalCompiled% zeroExtend)
local notation "mollifiedCoefficient_contDiff" => (weakLocalCompiled% mollifiedCoefficient_contDiff)
local notation "curl_shiftedKernel_test" => (weakLocalCompiled% curl_shiftedKernel_test)
local notation "curl_inner_mollifiedDerivative" => (weakLocalCompiled% curl_inner_mollifiedDerivative)
local notation "mollifiedCoefficient_strongL2" => (weakLocalCompiled% mollifiedCoefficient_strongL2)

private theorem R3_actual_rfl : R3 = EuclideanSpace ℝ (Fin 3) := rfl
private theorem HSU2_actual_rfl : HSU2 =
    KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2 := rfl

private theorem ae_constant_of_L2_approximation (center : R3) (s : ℝ) (f : R3 → HSU2) (q : ℕ → R3 → HSU2) (w : ℕ → HSU2) (hs : 0 < s) (hf : MemLp f 2 (volume.restrict (Metric.ball center s))) (hq : ∀ n : ℕ, MemLp (q n) 2 (volume.restrict (Metric.ball center s))) (hconst : ∀ n : ℕ, q n =ᵐ[volume.restrict (Metric.ball center s)] (fun _ => w n)) (hlim : Tendsto (fun n : ℕ => eLpNorm (fun x => q n x - f x) 2 (volume.restrict (Metric.ball center s))) atTop (𝓝 (0 : ℝ≥0∞))) : ∃ z : HSU2, f =ᵐ[volume.restrict (Metric.ball center s)] (fun _ => z) := by
  let μ : Measure R3 := volume.restrict (Metric.ball center s)
  have hballPos : 0 < (volume : Measure R3) (Metric.ball center s) :=
    Metric.measure_ball_pos volume center hs
  have hballFin : (volume : Measure R3) (Metric.ball center s) < ⊤ :=
    measure_ball_lt_top
  letI : IsFiniteMeasure μ := ⟨by simpa [μ] using hballFin⟩
  have hμpos : 0 < μ.real Set.univ := by
    simpa [μ, Measure.real] using
      (ENNReal.toReal_pos hballPos.ne' hballFin.ne)
  let K : ℝ := μ.real Set.univ ^ (1 / (2 : ℝ≥0∞).toReal)
  have hK : 0 < K := Real.rpow_pos_of_pos hμpos _
  let C : HSU2 →L[ℝ] Lp HSU2 2 μ := Lp.constL 2 μ ℝ
  have hCapply (a : HSU2) : C a = Lp.const 2 μ a := by
    rfl
  have hCnorm (a : HSU2) : ‖C a‖ = ‖a‖ * K := by
    rw [hCapply]
    simpa only [K] using
      (Lp.norm_const' 2 μ a (by norm_num) (by norm_num))
  have hCdist (a b : HSU2) : dist (C a) (C b) = dist a b * K := by
    calc
      dist (C a) (C b) = ‖C a - C b‖ := dist_eq_norm _ _
      _ = ‖C (a - b)‖ := by rw [map_sub]
      _ = ‖a - b‖ * K := hCnorm (a - b)
      _ = dist a b * K := by rw [dist_eq_norm]
  have hUconst (n : ℕ) : (hq n).toLp (q n) = C (w n) := by
    rw [hCapply]
    apply Lp.ext
    exact ((hq n).coeFn_toLp).trans
      ((hconst n).trans (Lp.coeFn_const 2 μ (w n)).symm)
  have hUlim :
      Tendsto (fun n : ℕ => (hq n).toLp (q n)) atTop (𝓝 (hf.toLp f)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' q hq f hf).2
    have hsub (n : ℕ) : q n - f = (fun x => q n x - f x) := by
      funext x
      rfl
    simpa only [hsub] using hlim
  have hClim :
      Tendsto (fun n : ℕ => C (w n)) atTop (𝓝 (hf.toLp f)) := by
    have heq : (fun n : ℕ => (hq n).toLp (q n)) = (fun n : ℕ => C (w n)) := by
      funext n
      exact hUconst n
    rw [heq] at hUlim
    exact hUlim
  have hwCauchy : CauchySeq w := by
    apply Metric.cauchySeq_iff.2
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hClim.cauchySeq
      (ε * K) (mul_pos hε hK)
    refine ⟨N, ?_⟩
    intro m hm n hn
    have hd : dist (w m) (w n) * K < ε * K := by
      simpa only [hCdist] using hN m hm n hn
    by_contra hbad
    have hge : ε ≤ dist (w m) (w n) := le_of_not_gt hbad
    have hscaled : ε * K ≤ dist (w m) (w n) * K :=
      mul_le_mul_of_nonneg_right hge hK.le
    exact (not_lt_of_ge hscaled) hd
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hwCauchy
  have hCz : Tendsto (fun n : ℕ => C (w n)) atTop (𝓝 (C z)) :=
    (C.continuous.tendsto z).comp hz
  have hEq : hf.toLp f = C z := tendsto_nhds_unique hClim hCz
  have hEqConst : hf.toLp f = Lp.const 2 μ z := hEq.trans (hCapply z)
  refine ⟨z, ?_⟩
  have hAE : (hf.toLp f : R3 → HSU2) =ᵐ[μ] (fun _ => z) := by
    rw [hEqConst]
    exact Lp.coeFn_const 2 μ z
  exact hf.coeFn_toLp.symm.trans hAE

private theorem ae_constant_of_inner_balls (center : R3) (r : ℝ) (f : R3 → HSU2) (hr : 0 < r) (hinner : ∀ s : ℝ, 0 < s → s < r → ∃ w : HSU2, f =ᵐ[volume.restrict (Metric.ball center s)] (fun _ => w)) : ∃ w : HSU2, f =ᵐ[volume.restrict (Metric.ball center r)] (fun _ => w) := by
  classical
  have hrhalf : 0 < r / 2 := half_pos hr
  have hhalfr : r / 2 < r := by linarith
  obtain ⟨w, hw⟩ := hinner (r / 2) hrhalf hhalfr
  letI : (ae ((volume : Measure R3).restrict (Metric.ball center (r / 2)))).NeBot :=
    ae_restrict_neBot.mpr
      (ne_of_gt (Metric.measure_ball_pos (volume : Measure R3) center hrhalf))
  have hsame (s : ℝ) (hs : 0 < s) (hsr : s < r) (hbs : r / 2 ≤ s) :
      f =ᵐ[volume.restrict (Metric.ball center s)] (fun _ => w) := by
    obtain ⟨v, hv⟩ := hinner s hs hsr
    have hvbase : f =ᵐ[volume.restrict (Metric.ball center (r / 2))]
        (fun _ => v) :=
      ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hbs) hv
    have hconstants : (fun _ : R3 => w) =ᵐ[
        volume.restrict (Metric.ball center (r / 2))] (fun _ => v) :=
      hw.symm.trans hvbase
    obtain ⟨x, hx⟩ := hconstants.exists
    exact hv.trans (Filter.Eventually.of_forall (fun _ => hx.symm))
  let Q : Type := {q : ℚ // r / 2 < (q : ℝ) ∧ (q : ℝ) < r}
  let U : Q → Set R3 := fun q => Metric.ball center (q.1 : ℝ)
  have hcover : Metric.ball center r = ⋃ q : Q, U q := by
    ext x
    constructor
    · intro hx
      have hxr : dist x center < r := Metric.mem_ball.mp hx
      obtain ⟨q, hq, hqr⟩ := exists_rat_btwn
        (max_lt_iff.mpr ⟨hhalfr, hxr⟩ : max (r / 2) (dist x center) < r)
      refine Set.mem_iUnion.mpr ⟨⟨q, ?_, hqr⟩, ?_⟩
      · exact (le_max_left _ _).trans_lt hq
      · exact (le_max_right _ _).trans_lt hq
    · intro hx
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hx
      have hxq : dist x center < (q.1 : ℝ) := hq
      exact Metric.mem_ball.mpr (hxq.trans q.property.2)
  refine ⟨w, ?_⟩
  rw [hcover]
  apply (ae_eq_restrict_iUnion_iff U f (fun _ => w)).2
  intro q
  exact hsame (q.1 : ℝ) (hrhalf.trans q.property.1) q.property.2 q.property.1.le

/-- Weak derivative zero annihilates each derivative of the actual interior mollification. -/
private theorem mollified_inner_derivative_zero
    (R s : ℝ) (hsR : s < R) (f : R3 → HSU2)
    (ha : AEStronglyMeasurable f (volume.restrict (Metric.ball (0 : R3) R)))
    (ha2 : Integrable (fun x => ‖f x‖ ^ 2)
      (volume.restrict (Metric.ball (0 : R3) R)))
    (hweak : ∀ (i : Fin 3) (φ : R3 → ℝ) (v : HSU2),
      ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : R3) R →
      (∫ x, inner ℝ (f x) v *
        (fderiv ℝ φ x ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i))
          ∂volume.restrict (Metric.ball (0 : R3) R)) = 0) :
    ∀ (n : ℕ) (x : R3), x ∈ Metric.ball (0 : R3) s →
      fderiv ℝ (mollifiedCoefficient R s hsR f n) x = 0 := by
  intro n x hx
  have htest := curl_shiftedKernel_test R s hsR n x hx
  have hpair (i : Fin 3) (v : HSU2) :
      inner ℝ (fderiv ℝ (mollifiedCoefficient R s hsR f n) x
        ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i)) v = 0 := by
    have h := hweak i (fun y => mollifierKernel R s hsR n (x - y)) v
      htest.1 htest.2.1 htest.2.2.1
    have hneg : -(∫ y, inner ℝ (f y) v *
        (fderiv ℝ (mollifierKernel R s hsR n) (x - y)
          ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i))
          ∂volume.restrict (Metric.ball (0 : R3) R)) = 0 := by
      simpa only [htest.2.2.2, mul_neg, integral_neg] using h
    rw [curl_inner_mollifiedDerivative R s hsR f ha ha2 n x
      ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i) v]
    exact neg_eq_zero.mp hneg
  have hlin : (fderiv ℝ (mollifiedCoefficient R s hsR f n) x).toLinearMap = 0 := by
    apply (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)).toBasis.ext
    intro i
    change fderiv ℝ (mollifiedCoefficient R s hsR f n) x
      ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i) = 0
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp (hpair i _)
  ext d
  exact congrArg (fun L : R3 →ₗ[ℝ] HSU2 => L d) hlin

/-- Strong L² convergence of the actual mollifications transfers their inner-ball constants. -/
private theorem weak_gradient_zero_inner_ae_constant
    (R s : ℝ) (hs : 0 < s) (hsR : s < R) (f : R3 → HSU2)
    (ha : AEStronglyMeasurable f (volume.restrict (Metric.ball (0 : R3) R)))
    (ha2 : Integrable (fun x => ‖f x‖ ^ 2)
      (volume.restrict (Metric.ball (0 : R3) R)))
    (hweak : ∀ (i : Fin 3) (φ : R3 → ℝ) (v : HSU2),
      ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : R3) R →
      (∫ x, inner ℝ (f x) v *
        (fderiv ℝ φ x ((EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i))
          ∂volume.restrict (Metric.ball (0 : R3) R)) = 0) :
    ∃ w : HSU2, f =ᵐ[volume.restrict (Metric.ball (0 : R3) s)] (fun _ => w) := by
  classical
  let q : ℕ → R3 → HSU2 := mollifiedCoefficient R s hsR f
  let w : ℕ → HSU2 := fun n => q n 0
  have hderiv := mollified_inner_derivative_zero R s hsR f ha ha2 hweak
  have hqconst (n : ℕ) : ∀ x ∈ Metric.ball (0 : R3) s, q n x = w n := by
    intro x hx
    have hd : Differentiable ℝ (q n) :=
      (mollifiedCoefficient_contDiff R s hsR f ha ha2 n ⊤).differentiable (by simp)
    exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero
      (convex_ball (0 : R3) s).isPreconnected hd.differentiableOn
      (fun y hy => hderiv n y hy) hx (Metric.mem_ball_self hs)
  have hstrong := mollifiedCoefficient_strongL2 R s hs hsR f ha ha2
  have hfR : MemLp f 2 (volume.restrict (Metric.ball (0 : R3) R)) :=
    (memLp_two_iff_integrable_sq_norm ha).2 ha2
  have hμ : volume.restrict (Metric.ball (0 : R3) s) ≤
      volume.restrict (Metric.ball (0 : R3) R) :=
    Measure.restrict_mono_set volume (Metric.ball_subset_ball hsR.le)
  have hf : MemLp f 2 (volume.restrict (Metric.ball (0 : R3) s)) :=
    MemLp.mono_measure hμ hfR
  have hq : ∀ n : ℕ, MemLp (q n) 2
      (volume.restrict (Metric.ball (0 : R3) s)) := fun n =>
    MemLp.mono_measure Measure.restrict_le_self (hstrong.1 n)
  have hzext : zeroExtend R f =ᵐ[volume.restrict (Metric.ball (0 : R3) s)] f := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    change (Metric.ball (0 : R3) R).indicator f x = f x
    exact Set.indicator_of_mem (Metric.ball_subset_ball hsR.le hx) f
  have hbound (n : ℕ) :
      eLpNorm (fun x => q n x - f x) 2
        (volume.restrict (Metric.ball (0 : R3) s)) ≤
      eLpNorm (fun x => q n x - zeroExtend R f x) 2 (volume : Measure R3) := by
    calc
      eLpNorm (fun x => q n x - f x) 2
          (volume.restrict (Metric.ball (0 : R3) s)) =
        eLpNorm (fun x => q n x - zeroExtend R f x) 2
          (volume.restrict (Metric.ball (0 : R3) s)) :=
        eLpNorm_congr_ae (hzext.mono fun x hx => congrArg (fun z => q n x - z) hx.symm)
      _ ≤ _ := eLpNorm_mono_measure _ Measure.restrict_le_self
  have hlim : Tendsto (fun n : ℕ => eLpNorm (fun x => q n x - f x) 2
      (volume.restrict (Metric.ball (0 : R3) s))) atTop (𝓝 (0 : ℝ≥0∞)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0) from tendsto_const_nhds)
      hstrong.2 (fun _ => bot_le) hbound
  apply ae_constant_of_L2_approximation (0 : R3) s f q w hs hf hq
  · intro n
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact hqconst n x hx
  · exact hlim

/-- The origin-centered endpoint, before the genuine volume-preserving translation. -/
private theorem weak_gradient_zero_ae_constant_origin :
∀ (r : ℝ) (f : R3 → HSU2),
  0 < r →
  let μr : Measure R3 := volume.restrict (Metric.ball (0 : R3) r)
  let e : Fin 3 → R3 := fun i =>
    (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i
  AEStronglyMeasurable f μr →
  Integrable (fun x => ‖f x‖ ^ 2) μr →
  (∀ (i : Fin 3) (φ : R3 → ℝ) (v : HSU2),
    ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
    tsupport φ ⊆ Metric.ball (0 : R3) r →
    (∫ x, inner ℝ (f x) v * (fderiv ℝ φ x (e i)) ∂μr) = 0) →
  ∃ w : HSU2, f =ᵐ[μr] (fun _ => w) := by
  intro r f hr μr e ha ha2 hweak
  apply ae_constant_of_inner_balls (0 : R3) r f hr
  intro s hs hsr
  exact weak_gradient_zero_inner_ae_constant r s hs hsr f ha ha2 hweak

/-
Private translation adapter fragment only.
Context supplied by the canonical author: the public Parent aliases R3 and HSU2,
MeasureTheory/Topology notation, and existing genuine HilbertSU2 instances.
No imports, namespace/section commands, new instances, axioms, or public providers.
hzero is the origin theorem proved privately in this same module.
Draft only: neither parsed nor compiled; all formal validation remains UNKNOWN.
-/
private theorem weak_gradient_zero_ae_constant_on_ball_of_origin
    (hzero :
      ∀ (r : ℝ) (f : R3 → HSU2),
        0 < r →
        let μr : Measure R3 := volume.restrict (Metric.ball (0 : R3) r)
        let e : Fin 3 → R3 := fun i =>
          (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i
        AEStronglyMeasurable f μr →
        Integrable (fun x => ‖f x‖ ^ 2) μr →
        (∀ (i : Fin 3) (φ : R3 → ℝ) (v : HSU2),
          ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
          tsupport φ ⊆ Metric.ball (0 : R3) r →
          (∫ x, inner ℝ (f x) v * (fderiv ℝ φ x (e i)) ∂μr) = 0) →
        ∃ w : HSU2, f =ᵐ[μr] (fun _ => w)) :
    ∀ (center : R3) (r : ℝ) (f : R3 → HSU2),
      0 < r →
      let μr : Measure R3 := volume.restrict (Metric.ball center r)
      let e : Fin 3 → R3 := fun i =>
        (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i
      AEStronglyMeasurable f μr →
      Integrable (fun x => ‖f x‖ ^ 2) μr →
      (∀ (i : Fin 3) (φ : R3 → ℝ) (v : HSU2),
        ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
        tsupport φ ⊆ Metric.ball center r →
        (∫ x, inner ℝ (f x) v * (fderiv ℝ φ x (e i)) ∂μr) = 0) →
      ∃ w : HSU2, f =ᵐ[μr] (fun _ => w) := by
  intro center r f hr
  dsimp only
  intro hf hL2 hweak
  let μ0 : Measure R3 := volume.restrict (Metric.ball (0 : R3) r)
  let μr : Measure R3 := volume.restrict (Metric.ball center r)
  let e : Fin 3 → R3 := fun i =>
    (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i
  let f0 : R3 → HSU2 := fun x => f (center + x)

  have hTpre :
      (fun x : R3 => center + x) ⁻¹' Metric.ball center r =
        Metric.ball (0 : R3) r := by
    simpa only [neg_add_cancel] using
      (Metric.preimage_add_left_ball center center r)
  have hSpre :
      (fun y : R3 => -center + y) ⁻¹' Metric.ball (0 : R3) r =
        Metric.ball center r := by
    simpa only [neg_neg, add_zero] using
      (Metric.preimage_add_left_ball (-center) (0 : R3) r)
  have hT : MeasurePreserving (fun x : R3 => center + x) μ0 μr := by
    simpa only [hTpre, μ0, μr] using
      (measurePreserving_add_left (volume : Measure R3) center).restrict_preimage
        (measurableSet_ball : MeasurableSet (Metric.ball center r))
  have hS : MeasurePreserving (fun y : R3 => -center + y) μr μ0 := by
    simpa only [hSpre, μ0, μr] using
      (measurePreserving_add_left (volume : Measure R3) (-center)).restrict_preimage
        (measurableSet_ball : MeasurableSet (Metric.ball (0 : R3) r))
  have hTemb : MeasurableEmbedding (fun x : R3 => center + x) := by
    simpa only [Homeomorph.coe_addLeft] using
      (Homeomorph.addLeft center).measurableEmbedding

  have hf0 : AEStronglyMeasurable f0 μ0 := by
    simpa only [f0, Function.comp_def] using
      hf.comp_quasiMeasurePreserving hT.quasiMeasurePreserving
  have hL20 : Integrable (fun x => ‖f0 x‖ ^ 2) μ0 := by
    simpa only [f0, Function.comp_def] using
      hT.integrable_comp_of_integrable hL2

  have hweak0 :
      ∀ (i : Fin 3) (ψ : R3 → ℝ) (v : HSU2),
        ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Metric.ball (0 : R3) r →
        (∫ x, inner ℝ (f0 x) v * (fderiv ℝ ψ x (e i)) ∂μ0) = 0 := by
    intro i ψ v hψsmooth hψcompact hψsupport
    let φ : R3 → ℝ := fun y => ψ (-center + y)
    have hSsmooth :
        ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) (fun y : R3 => -center + y) :=
      contDiff_const.add contDiff_id
    have hφsmooth : ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ := by
      simpa only [φ, Function.comp_def] using hψsmooth.comp hSsmooth
    have hφcompact : HasCompactSupport φ := by
      simpa only [φ, Function.comp_def, Homeomorph.coe_addLeft] using
        hψcompact.comp_homeomorph (Homeomorph.addLeft (-center))
    have hφsupport : tsupport φ ⊆ Metric.ball center r := by
      have hts : tsupport φ ⊆ (fun y : R3 => -center + y) ⁻¹' tsupport ψ := by
        simpa only [φ, Function.comp_def] using
          (tsupport_comp_subset_preimage ψ (f := fun y : R3 => -center + y)
            (continuous_const.add continuous_id :
              Continuous (fun y : R3 => -center + y)))
      calc
        tsupport φ ⊆ (fun y : R3 => -center + y) ⁻¹' tsupport ψ := hts
        _ ⊆ (fun y : R3 => -center + y) ⁻¹' Metric.ball (0 : R3) r :=
          Set.preimage_mono hψsupport
        _ = Metric.ball center r := hSpre
    have hφderiv (x : R3) :
        fderiv ℝ φ (center + x) = fderiv ℝ ψ x := by
      simpa only [φ, neg_add_cancel_left] using
        (fderiv_comp_add_left (𝕜 := ℝ) (f := ψ) (x := center + x) (-center))
    calc
      (∫ x, inner ℝ (f0 x) v * (fderiv ℝ ψ x (e i)) ∂μ0) =
          ∫ x, inner ℝ (f (center + x)) v *
            (fderiv ℝ φ (center + x) (e i)) ∂μ0 := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          change inner ℝ (f0 x) v * (fderiv ℝ ψ x (e i)) =
            inner ℝ (f (center + x)) v * (fderiv ℝ φ (center + x) (e i))
          rw [hφderiv x]
      _ = ∫ y, inner ℝ (f y) v * (fderiv ℝ φ y (e i)) ∂μr :=
        hT.integral_comp hTemb
          (fun y => inner ℝ (f y) v * (fderiv ℝ φ y (e i)))
      _ = 0 := hweak i φ v hφsmooth hφcompact hφsupport

  obtain ⟨w, hw⟩ := hzero r f0 hr hf0 hL20 hweak0
  refine ⟨w, ?_⟩
  have hback : (fun y : R3 => f0 (-center + y)) =ᵐ[μr] (fun _ => w) :=
    hS.quasiMeasurePreserving.ae_eq_comp hw
  simpa [f0, add_assoc] using hback

theorem weak_gradient_zero_ae_constant_on_ball :
∀ (center : R3) (r : ℝ) (f : R3 → HSU2),
  0 < r →
  let μr : Measure R3 := volume.restrict (Metric.ball center r)
  let e : Fin 3 → R3 := fun i =>
    (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i
  AEStronglyMeasurable f μr →
  Integrable (fun x => ‖f x‖ ^ 2) μr →
  (∀ (i : Fin 3) (φ : R3 → ℝ) (v : HSU2),
    ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
    tsupport φ ⊆ Metric.ball center r →
    (∫ x, inner ℝ (f x) v * (fderiv ℝ φ x (e i)) ∂μr) = 0) →
  ∃ w : HSU2, f =ᵐ[μr] (fun _ => w) := by
  exact weak_gradient_zero_ae_constant_on_ball_of_origin
    weak_gradient_zero_ae_constant_origin

end KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitiveRigidity
