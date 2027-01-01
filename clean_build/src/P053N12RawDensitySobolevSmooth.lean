import KnotHolonomy.ContractRevision20261020.NativeFourierSobolevContinuity
import KnotHolonomy.ContractRevision20261020.NativeLocalFourierContinuity
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! Finite-order smooth representatives derived from the adopted Fourier
Sobolev definition. This is an analytic helper for the actual time lift. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open Set Function Filter MeasureTheory FourierTransform FourierTransformInv
open scoped Topology ContDiff ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeFourierRegularity

private def fourierDecay (m : ℕ) (x : Model 4) : ℝ :=
  (1+‖x‖^2) ^ (-(m:ℝ)-3)

private theorem fourierDecay_positive (m : ℕ) (x : Model 4) :
    0 < fourierDecay m x :=
  Real.rpow_pos_of_pos (by positivity) _

private theorem fourierDecay_continuous (m : ℕ) : Continuous (fourierDecay m) :=
  (Function.hasTemperateGrowth_one_add_norm_sq_rpow (Model 4) (-(m:ℝ)-3)).1.continuous

private theorem fourierDecay_zero_L2 : MemLp (fourierDecay 0) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (fourierDecay_continuous 0).aestronglyMeasurable).2
  have h := integrable_rpow_neg_one_add_norm_sq (E := Model 4) (μ := volume) (r := 12)
    (by norm_num [finrank_euclideanSpace])
  convert h using 1
  funext x
  simp only [fourierDecay, Nat.cast_zero, neg_zero, zero_sub, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < 1+‖x‖^2) _)]
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 1+‖x‖^2)]
  norm_num

/-- Every requested polynomial moment is controlled by the same genuine
L² Bessel decay factor in dimension four. -/
private theorem fourierDecay_weighted_L2 (m n : ℕ) (hn : n ≤ m) :
    MemLp (fun x : Model 4 => ‖x‖^n * fourierDecay m x) 2 volume := by
  apply fourierDecay_zero_L2.mono'
    ((continuous_norm.pow n).mul (fourierDecay_continuous m)).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  have hbase : 0 < 1+‖x‖^2 := by positivity
  have hone : 1 ≤ 1+‖x‖^2 := by nlinarith [sq_nonneg ‖x‖]
  have hr : ‖x‖ ≤ 1+‖x‖^2 := by nlinarith [sq_nonneg (‖x‖-1)]
  have hp : ‖x‖^n ≤ (1+‖x‖^2)^m :=
    (pow_le_pow_left₀ (norm_nonneg x) hr n).trans (pow_le_pow_right₀ hone hn)
  change ‖‖x‖^n * fourierDecay m x‖ ≤ fourierDecay 0 x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) n)
    (fourierDecay_positive m x).le)]
  calc
    _ ≤ (1+‖x‖^2)^m * fourierDecay m x :=
      mul_le_mul_of_nonneg_right hp (fourierDecay_positive m x).le
    _ = fourierDecay 0 x := by
      unfold fourierDecay
      rw [← Real.rpow_natCast, ← Real.rpow_add hbase]
      congr 1
      push_cast
      ring

private theorem fourierDecay_L2 (m : ℕ) : MemLp (fourierDecay m) 2 volume := by
  simpa only [pow_zero, one_mul] using fourierDecay_weighted_L2 m 0 (Nat.zero_le m)

/-- A finite Sobolev order supplies the polynomial Fourier moments needed
by the actual differentiated inverse Fourier integral. -/
theorem sobolev_fourier_finite_moments (m : ℕ)
    (f : TemperedDistribution (Model 4) ℂ)
    (hf : TemperedDistribution.MemSobolev (2*(m:ℝ)+6) 2 f) :
    ∃ v : Lp ℂ 1 (volume : Measure (Model 4)),
      fourier f = Lp.toTemperedDistribution v ∧
        ∀ n : ℕ, n ≤ m → Integrable (fun x : Model 4 => ‖x‖^n * ‖v x‖) volume := by
  obtain ⟨w,hw⟩ := TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier.mp hf
  have hsc : MemLp (fun x : Model 4 => (fourierDecay m x : ℂ)) 2 volume :=
    (fourierDecay_L2 m).ofReal
  let v : Lp ℂ 1 (volume : Measure (Model 4)) := hsc.toLp _ • w
  have htneg : Function.HasTemperateGrowth (fun x : Model 4 => (fourierDecay m x : ℂ)) :=
    Complex.hasTemperateGrowth_ofReal.comp
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow (Model 4) (-(m:ℝ)-3))
  have htpos : Function.HasTemperateGrowth
      (fun x : Model 4 => (((1+‖x‖^2)^((2*(m:ℝ)+6)/2):ℝ):ℂ)) :=
    Complex.hasTemperateGrowth_ofReal.comp
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow (Model 4) ((2*(m:ℝ)+6)/2))
  have hcancel :
      (fun x : Model 4 => (((1+‖x‖^2)^((2*(m:ℝ)+6)/2):ℝ):ℂ)) *
        (fun x : Model 4 => (fourierDecay m x:ℂ)) = fun _ => (1:ℂ) := by
    funext x
    change (((1+‖x‖^2)^((2*(m:ℝ)+6)/2):ℝ):ℂ) *
      (((1+‖x‖^2)^(-(m:ℝ)-3):ℝ):ℂ) = 1
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity : 0 < 1+‖x‖^2)]
    have he : (2*(m:ℝ)+6)/2 + (-(m:ℝ)-3) = 0 := by ring
    rw [he, Real.rpow_zero, Complex.ofReal_one]
  have hdist : fourier f = Lp.toTemperedDistribution v := by
    dsimp only [v]
    rw [Lp.toTemperedDistribution_smul_eq htneg hsc w, ← hw,
      TemperedDistribution.smulLeftCLM_smulLeftCLM_apply htpos htneg,
      hcancel, TemperedDistribution.smulLeftCLM_const, one_smul]
  refine ⟨v,hdist,?_⟩
  have hvcoe : (fun x => v x) =ᵐ[volume]
      (fun x => (fourierDecay m x : ℂ) * w x) := by
    filter_upwards [Lp.coeFn_lpSMul (r := 1) (hsc.toLp _) w, hsc.coeFn_toLp] with x hx hy
    change v x = ((hsc.toLp _ : Lp ℂ 2 volume) x) • w x at hx
    rw [hx,hy]
    rfl
  intro n hn
  have hint := (fourierDecay_weighted_L2 m n hn).integrable_mul (Lp.memLp w).norm
  apply hint.congr
  filter_upwards [hvcoe] with x hx
  change (‖x‖^n * fourierDecay m x) * ‖w x‖ = ‖x‖^n * ‖v x‖
  rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (fourierDecay_positive m x)]
  ring


private theorem L2_ae_inverseFourier_of_distribution
    (u : Lp ℂ 2 (volume : Measure (Model 4)))
    (v : Lp ℂ 1 (volume : Measure (Model 4)))
    (h : fourier (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution v) :
    (fun x => u x) =ᵐ[volume] (fun x => Real.Lp.fourierTransformInv v x) := by
  let F := Real.Lp.fourierTransformInv v
  have hdist : Lp.toTemperedDistribution u = fourierInv (Lp.toTemperedDistribution v) := by
    rw [← h, FourierPair.fourierInv_fourier_eq]
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp u).locallyIntegrable (by norm_num)) F.continuous.locallyIntegrable
  intro test ht hs
  have hc : HasCompactSupport (fun x => (test x : ℂ)) := hs.comp_left (g := Complex.ofReal) rfl
  have hd : ContDiff ℝ ∞ (fun x => (test x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ht
  let t : SchwartzMap (Model 4) ℂ := hc.toSchwartzMap hd
  calc
    (∫ x, test x • u x) = (Lp.toTemperedDistribution u) t := by
      rw [Lp.toTemperedDistribution_apply]
      rfl
    _ = (fourierInv (Lp.toTemperedDistribution v)) t := congrArg (fun d => d t) hdist
    _ = (Lp.toTemperedDistribution v) (fourierInv t) :=
      TemperedDistribution.fourierInv_apply _ _
    _ = ∫ x, (fourierInv t) x • v x := Lp.toTemperedDistribution_apply _ _
    _ = ∫ x, t x • F x := (nativeInverseFourier_L1_testPairing v t).symm
    _ = ∫ x, test x • F x := rfl

/-- A genuine finite differentiability representative of the original
L² function, obtained by differentiating its actual inverse Fourier
integral. This strengthens the retained continuity embedding. -/
theorem sobolev_L2_exists_contDiff (m : ℕ)
    (u : Lp ℂ 2 (volume : Measure (Model 4)))
    (hu : TemperedDistribution.MemSobolev (2*(m:ℝ)+6) 2 (Lp.toTemperedDistribution u)) :
    ∃ g : Model 4 → ℂ, ContDiff ℝ m g ∧ (fun x => u x) =ᵐ[volume] g := by
  obtain ⟨v,hv,hmom⟩ := sobolev_fourier_finite_moments m (Lp.toTemperedDistribution u) hu
  refine ⟨fun x => Real.Lp.fourierTransformInv v x,?_,L2_ae_inverseFourier_of_distribution u v hv⟩
  have hfourier : ContDiff ℝ (m:ℕ∞) (fourier (fun x : Model 4 => v x)) :=
    Real.contDiff_fourier (fun n hn => hmom n (by exact_mod_cast hn))
  have hcomp := hfourier.comp (contDiff_neg : ContDiff ℝ (m:ℕ∞) (fun x : Model 4 => -x))
  have heq : (fun x => Real.Lp.fourierTransformInv v x) =
      (fun x : Model 4 => fourier (fun y => v y) (-x)) := by
    funext x
    exact (Real.Lp.fourierTransformInv_apply v x).trans (Real.fourierInv_eq_fourier_neg _ x)
  rw [heq]
  exact hcomp

#print axioms sobolev_fourier_finite_moments
#print axioms sobolev_L2_exists_contDiff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
