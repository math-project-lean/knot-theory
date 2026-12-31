import KnotHolonomy.ProofExecution20261113.S4ProjectedFiniteSpinCurvatureContraction
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Normed.Lp.PiLp

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4IdentityFilteredHeatCoefficient

open MeasureTheory Manifold KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology Manifold BigOperators Matrix Matrix.Norms.Elementwise

private abbrev SIdx := Fin 2 ⊕ Fin 2
private abbrev MIdx := SIdx × Fin 2
private abbrev KMat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev SMat := Matrix SIdx SIdx ℂ
private abbrev MMat := Matrix MIdx MIdx ℂ

private theorem norm_matrix_mul_le (A B : MMat) :
    ‖A * B‖ ≤ (Fintype.card MIdx : ℝ) * ‖A‖ * ‖B‖ := by
  have hnn : 0 ≤ (Fintype.card MIdx : ℝ) * ‖A‖ * ‖B‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg hnn).2 fun i => ?_
  refine (pi_norm_le_iff_of_nonneg hnn).2 fun j => ?_
  calc
    ‖(A * B) i j‖ = ‖∑ k : MIdx, A i k * B k j‖ := rfl
    _ ≤ ∑ k : MIdx, ‖A i k * B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : MIdx, ‖A‖ * ‖B‖ := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul]
      exact mul_le_mul
        ((norm_le_pi_norm (A i) k).trans (norm_le_pi_norm A i))
        ((norm_le_pi_norm (B k) j).trans (norm_le_pi_norm B k))
        (norm_nonneg _) (norm_nonneg _)
    _ = (Fintype.card MIdx : ℝ) * ‖A‖ * ‖B‖ := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private def mulBL : MMat →L[ℝ] MMat →L[ℝ] MMat :=
  (LinearMap.mul ℝ MMat).mkContinuous₂ (Fintype.card MIdx : ℝ) norm_matrix_mul_le

private theorem mulBL_apply (A B : MMat) : mulBL A B = A * B := rfl

private theorem hasDerivAt_matrix_mul {u v : ℝ → MMat} {u' v' : MMat} {x : ℝ}
    (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun r => u r * v r) (u' * v x + u x * v') x := by
  simpa only [mulBL_apply, add_comm] using
    mulBL.hasDerivAt_of_bilinear (fun _ => hu) (fun _ => hv)

private theorem contDiff_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → MMat} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    ContDiff ℝ 2 (fun p => u p * v p) := by
  have hcomp : ContDiff ℝ 2 ((fun q : MMat × MMat => mulBL q.1 q.2) ∘ fun p => (u p, v p)) :=
    (mulBL.isBoundedBilinearMap.contDiff (n := 2)).comp (hu.prodMk hv)
  simpa only [Function.comp_def, mulBL_apply] using hcomp

private theorem intervalIntegral_pow_zero_one (k : ℕ) :
    (∫ s in (0 : ℝ)..1, s ^ k) = 1 / ((k : ℝ) + 1) := by
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => s ^ (k + 1) / ((k : ℝ) + 1)) (x ^ k) x := by
    intro x _
    have h1 := (hasDerivAt_pow (k + 1) x).div_const ((k : ℝ) + 1)
    simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      mul_div_cancel_left₀ _ hk] using h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_pow k).intervalIntegrable 0 1)]
  simp [one_pow, zero_pow (Nat.succ_ne_zero k)]

private theorem continuous_intervalIntegral_zero_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℝ → ℝ → E) (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2) :
    Continuous fun r : ℝ => ∫ s in (0 : ℝ)..1, F r s := by
  rw [continuous_iff_continuousAt]
  intro r₀
  have hK : IsCompact (Set.Icc (r₀ - 1) (r₀ + 1) ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ : ℝ => C) ?_ ?_
    intervalIntegrable_const ?_
  · exact Filter.Eventually.of_forall fun r =>
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine Filter.eventually_of_mem
      (Ioo_mem_nhds (a := r₀ - 1) (b := r₀ + 1) (by linarith) (by linarith)) fun r hr => ?_
    refine Filter.Eventually.of_forall fun s hs => ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    exact hC (r, s) ⟨⟨hr.1.le, hr.2.le⟩, ⟨hs.1.le, hs.2⟩⟩
  · refine Filter.Eventually.of_forall fun s _ => ?_
    exact (hF.comp (continuous_id.prodMk continuous_const)).continuousAt

private theorem hasDerivAt_intervalIntegral_weighted
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {w : ℝ → ℝ} (hw : Continuous w) {g : ℝ → E} (hg : ContDiff ℝ 1 g) (r₀ : ℝ) :
    HasDerivAt (fun r : ℝ => ∫ s in (0 : ℝ)..1, w s • g (s * r))
      (∫ s in (0 : ℝ)..1, (w s * s) • deriv g (s * r₀)) r₀ := by
  have heq_fn : (fun r : ℝ => ∫ s in (0 : ℝ)..1, w s • g (s * r)) =
      (fun r : ℝ => ∫ s, w s • g (s * r) ∂(volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    funext r
    exact intervalIntegral.integral_of_le zero_le_one
  have heq_val : (∫ s in (0 : ℝ)..1, (w s * s) • deriv g (s * r₀)) =
      ∫ s, (w s * s) • deriv g (s * r₀) ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    intervalIntegral.integral_of_le zero_le_one
  rw [heq_fn, heq_val]
  let F : ℝ → ℝ → E := fun r s => w s • g (s * r)
  let F' : ℝ → ℝ → E := fun r s => (w s * s) • deriv g (s * r)
  have hF'_joint : Continuous fun p : ℝ × ℝ => F' p.1 p.2 :=
    ((hw.comp continuous_snd).mul continuous_snd).smul
      (hg.continuous_deriv_one.comp (continuous_snd.mul continuous_fst))
  have hK : IsCompact (Set.Icc (r₀ - 1) (r₀ + 1) ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF'_joint.continuousOn
  have hdiff : ∀ s : ℝ, ∀ r : ℝ, HasDerivAt (fun x : ℝ => F x s) (F' r s) r := by
    intro s r
    have hmul : HasDerivAt (fun x : ℝ => s * x) s r := hasDerivAt_const_mul s
    have hcomp : HasDerivAt (fun x : ℝ => g (s * x)) (s • deriv g (s * r)) r :=
      (hg.differentiable one_ne_zero (s * r)).hasDerivAt.scomp r hmul
    have hsm : HasDerivAt (fun x : ℝ => w s • g (s * x)) (w s • (s • deriv g (s * r))) r :=
      hcomp.const_smul (w s)
    rw [smul_smul] at hsm
    exact hsm
  have hF_cont : ∀ r : ℝ, Continuous (F r) := fun r =>
    hw.smul (hg.continuous.comp (continuous_id.mul continuous_const))
  have hF'_cont : Continuous (F' r₀) :=
    (hw.mul continuous_id).smul (hg.continuous_deriv_one.comp (continuous_id.mul continuous_const))
  have hF_int : Integrable (F r₀) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((hF_cont r₀).intervalIntegrable 0 1)
  have hbound : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      ∀ r ∈ Set.Ioo (r₀ - 1) (r₀ + 1), ‖F' r s‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs r hr
    exact hC (r, s) ⟨⟨hr.1.le, hr.2.le⟩, ⟨hs.1.le, hs.2⟩⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.Ioo (r₀ - 1) (r₀ + 1))
    (Ioo_mem_nhds (a := r₀ - 1) (b := r₀ + 1) (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun r => (hF_cont r).aestronglyMeasurable)
    hF_int
    hF'_cont.aestronglyMeasurable
    hbound
    (integrable_const C)
    (Filter.Eventually.of_forall fun s r _ => hdiff s r)).2

private theorem radial_transport_integral_unique_general
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (j : ℕ) (f : ℝ → E) (hj : 0 < j) (hf : ContDiff ℝ 1 f) :
    let U := fun r : ℝ => -(∫ s in (0 : ℝ)..1, (s ^ (j - 1)) • f (s * r));
    ContDiff ℝ 1 U ∧ U 0 = - ((1 / (j : ℝ)) • f 0) ∧
    (∀ r : ℝ, r • deriv U r + (j : ℝ) • U r = -f r) ∧
    (∀ W : ℝ → E, ContDiff ℝ 1 W →
      (∀ r : ℝ, r • deriv W r + (j : ℝ) • W r = -f r) → W = U) := by
  intro U
  have hj1 : j - 1 + 1 = j := Nat.sub_add_cancel hj
  have hpow_mul : ∀ s : ℝ, s ^ (j - 1) * s = s ^ j := by
    intro s
    rw [← pow_succ, hj1]
  have hU_deriv : ∀ r : ℝ,
      HasDerivAt U (-(∫ s in (0 : ℝ)..1, (s ^ j) • deriv f (s * r))) r := by
    intro r
    have hpos := hasDerivAt_intervalIntegral_weighted (w := fun s : ℝ => s ^ (j - 1))
      (continuous_pow (j - 1)) hf r
    have hneg : HasDerivAt U (-(∫ s in (0 : ℝ)..1, (s ^ (j - 1) * s) • deriv f (s * r))) r :=
      hpos.neg
    simpa only [hpow_mul] using hneg
  have hderivU : deriv U = fun r : ℝ => -(∫ s in (0 : ℝ)..1, (s ^ j) • deriv f (s * r)) :=
    funext fun r => (hU_deriv r).deriv
  have hU_contDiff : ContDiff ℝ 1 U := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun r => (hU_deriv r).differentiableAt, ?_⟩
    rw [hderivU]
    refine (continuous_intervalIntegral_zero_one (fun r s => (s ^ j) • deriv f (s * r)) ?_).neg
    exact (continuous_snd.pow j).smul
      (hf.continuous_deriv_one.comp (continuous_snd.mul continuous_fst))
  have hU0 : U 0 = -((1 / (j : ℝ)) • f 0) := by
    dsimp only [U]
    simp only [mul_zero]
    rw [intervalIntegral.integral_smul_const, intervalIntegral_pow_zero_one (j - 1)]
    have hcast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
      exact_mod_cast hj1
    rw [hcast]
  have hODE : ∀ r : ℝ, r • deriv U r + (j : ℝ) • U r = -f r := by
    intro r
    rw [hderivU]
    dsimp only [U]
    have h1_int : IntervalIntegrable (fun s : ℝ => (s ^ j) • deriv f (s * r)) volume 0 1 :=
      ((continuous_pow j).smul
        (hf.continuous_deriv_one.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
    have h2_int : IntervalIntegrable (fun s : ℝ => (s ^ (j - 1)) • f (s * r)) volume 0 1 :=
      ((continuous_pow (j - 1)).smul
        (hf.continuous.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
    have hftc :
        (∫ s in (0 : ℝ)..1,
          (s ^ j) • (r • deriv f (s * r)) + ((j : ℝ) * s ^ (j - 1)) • f (s * r)) = f r := by
      have hderiv_phi : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => (t ^ j) • f (t * r))
            ((s ^ j) • (r • deriv f (s * r)) + ((j : ℝ) * s ^ (j - 1)) • f (s * r)) s := by
        intro s _
        have hcomp : HasDerivAt (fun t : ℝ => f (t * r)) (r • deriv f (s * r)) s :=
          (hf.differentiable one_ne_zero (s * r)).hasDerivAt.scomp s (hasDerivAt_mul_const r)
        exact (hasDerivAt_pow j s).fun_smul hcomp
      have hint_phi : IntervalIntegrable
          (fun s : ℝ => (s ^ j) • (r • deriv f (s * r)) + ((j : ℝ) * s ^ (j - 1)) • f (s * r))
          volume 0 1 := by
        have hc1 : Continuous fun s : ℝ => (s ^ j) • (r • deriv f (s * r)) :=
          (continuous_pow j).smul
            (continuous_const.smul
              (hf.continuous_deriv_one.comp (continuous_id.mul continuous_const)))
        have hc2 : Continuous fun s : ℝ => ((j : ℝ) * s ^ (j - 1)) • f (s * r) :=
          (continuous_const.mul (continuous_pow (j - 1))).smul
            (hf.continuous.comp (continuous_id.mul continuous_const))
        exact (hc1.add hc2).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_phi hint_phi]
      simp [one_pow, zero_pow hj.ne']
    have hcomb :
        r • -(∫ s in (0 : ℝ)..1, (s ^ j) • deriv f (s * r)) +
          (j : ℝ) • -(∫ s in (0 : ℝ)..1, (s ^ (j - 1)) • f (s * r)) =
        -(∫ s in (0 : ℝ)..1,
          (s ^ j) • (r • deriv f (s * r)) + ((j : ℝ) * s ^ (j - 1)) • f (s * r)) := by
      rw [smul_neg, smul_neg, ← neg_add]
      congr 1
      have h1s : IntervalIntegrable (fun s : ℝ => r • (s ^ j • deriv f (s * r))) volume 0 1 :=
        h1_int.smul r
      have h2s : IntervalIntegrable (fun s : ℝ => (j : ℝ) • (s ^ (j - 1) • f (s * r))) volume 0 1 :=
        h2_int.smul (j : ℝ)
      rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul,
        ← intervalIntegral.integral_add h1s h2s]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [smul_comm r (s ^ j), smul_smul]
    rw [hcomb, hftc]
  have hUnique : ∀ W : ℝ → E, ContDiff ℝ 1 W →
      (∀ r : ℝ, r • deriv W r + (j : ℝ) • W r = -f r) → W = U := by
    intro W hW hW_ode
    let D : ℝ → E := fun r => W r - U r
    have hD : ContDiff ℝ 1 D := hW.sub hU_contDiff
    have hD_ode : ∀ r : ℝ, r • deriv D r + (j : ℝ) • D r = 0 := by
      intro r
      have hdD : deriv D r = deriv W r - deriv U r :=
        ((hW.differentiable one_ne_zero r).hasDerivAt.fun_sub
          (hU_contDiff.differentiable one_ne_zero r).hasDerivAt).deriv
      rw [hdD]
      calc
        r • (deriv W r - deriv U r) + (j : ℝ) • (W r - U r)
            = (r • deriv W r + (j : ℝ) • W r) - (r • deriv U r + (j : ℝ) • U r) := by module
        _ = (-f r) - (-f r) := by rw [hW_ode r, hODE r]
        _ = 0 := sub_self _
    funext r
    have hpsi : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (t ^ j) • D (t * r)) 0 s := by
      intro s _
      have hD_at : HasDerivAt D (deriv D (s * r)) (s * r) :=
        (hD.differentiable one_ne_zero (s * r)).hasDerivAt
      have hcomp0 := HasDerivAt.scomp s hD_at (hasDerivAt_mul_const r)
      have hcomp : HasDerivAt (fun t : ℝ => D (t * r)) (r • deriv D (s * r)) s := hcomp0
      have hraw := (hasDerivAt_pow j s).fun_smul hcomp
      have hzero :
          (s ^ j) • (r • deriv D (s * r)) + ((j : ℝ) * s ^ (j - 1)) • D (s * r) = 0 := by
        calc
          (s ^ j) • (r • deriv D (s * r)) + ((j : ℝ) * s ^ (j - 1)) • D (s * r)
              = (s ^ (j - 1) * s) • (r • deriv D (s * r)) +
                  (s ^ (j - 1) * (j : ℝ)) • D (s * r) := by rw [hpow_mul, mul_comm (j : ℝ)]
          _ = s ^ (j - 1) • ((s * r) • deriv D (s * r) + (j : ℝ) • D (s * r)) := by
                rw [smul_add, smul_smul, smul_smul, smul_smul, mul_assoc]
          _ = s ^ (j - 1) • (0 : E) := by rw [hD_ode (s * r)]
          _ = 0 := smul_zero _
      rw [hzero] at hraw
      exact hraw
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hpsi intervalIntegrable_const
    simp only [intervalIntegral.integral_zero, one_pow, one_mul, one_smul,
      zero_pow hj.ne', zero_mul, zero_smul, sub_zero] at hsub
    exact sub_eq_zero.mp hsub.symm
  exact ⟨hU_contDiff, hU0, hODE, hUnique⟩

private theorem second_deriv_average_at_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : ℝ → E} (hφ : ContDiff ℝ 2 φ) :
    let I := fun r : ℝ => ∫ s in (0 : ℝ)..1, φ (s * r)
    I 0 = φ 0 ∧
    (∀ r : ℝ, HasDerivAt I (∫ s in (0 : ℝ)..1, s • deriv φ (s * r)) r) ∧
    HasDerivAt (deriv I) ((1 / 3 : ℝ) • deriv (deriv φ) 0) 0 := by
  intro I
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hI0 : I 0 = φ 0 := by
    simp only [I, mul_zero, intervalIntegral.integral_const, sub_zero, one_smul]
  have hI1 : ∀ r : ℝ, HasDerivAt I (∫ s in (0 : ℝ)..1, s • deriv φ (s * r)) r := by
    intro r
    have h := hasDerivAt_intervalIntegral_weighted (w := fun _ : ℝ => (1 : ℝ))
      continuous_const hφ1 r
    simpa only [one_smul, one_mul] using h
  have hderivI : deriv I = fun r : ℝ => ∫ s in (0 : ℝ)..1, s • deriv φ (s * r) :=
    funext fun r => (hI1 r).deriv
  have hφ' : ContDiff ℝ 1 (deriv φ) := by
    have h11 : (1 : WithTop ℕ∞) + 1 = 2 := by
      rw [← Nat.cast_one, ← Nat.cast_add]
      rfl
    exact (hφ.of_le h11.le).deriv'
  have hI2_raw : HasDerivAt (deriv I)
      (∫ s in (0 : ℝ)..1, (s * s) • deriv (deriv φ) (s * 0)) 0 := by
    rw [hderivI]
    exact hasDerivAt_intervalIntegral_weighted (w := id) continuous_id hφ' 0
  have hI2_val : (∫ s in (0 : ℝ)..1, (s * s) • deriv (deriv φ) (s * 0)) =
      (1 / 3 : ℝ) • deriv (deriv φ) 0 := by
    simp only [mul_zero, ← sq]
    rw [intervalIntegral.integral_smul_const, intervalIntegral_pow_zero_one 2]
    norm_num
  rw [hI2_val] at hI2_raw
  exact ⟨hI0, hI1, hI2_raw⟩

private theorem second_deriv_smul_at_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ → ℝ} (hα : ContDiff ℝ 2 α)
    {β β' : ℝ → E} {β''0 : E}
    (hβ : ∀ r : ℝ, HasDerivAt β (β' r) r) (hβ' : HasDerivAt β' β''0 0) :
    deriv (deriv fun r : ℝ => α r • β r) 0 =
      deriv (deriv α) 0 • β 0 + (2 : ℝ) • (deriv α 0 • β' 0) + α 0 • β''0 := by
  have h1 : ∀ r : ℝ, HasDerivAt (fun t : ℝ => α t • β t) (α r • β' r + deriv α r • β r) r :=
    fun r => (hα.differentiable two_ne_zero r).hasDerivAt.fun_smul (hβ r)
  have hd1 : deriv (fun t : ℝ => α t • β t) = fun r : ℝ => α r • β' r + deriv α r • β r :=
    funext fun r => (h1 r).deriv
  rw [hd1]
  have h2a : HasDerivAt (fun r : ℝ => α r • β' r) (α 0 • β''0 + deriv α 0 • β' 0) 0 :=
    (hα.differentiable two_ne_zero 0).hasDerivAt.fun_smul hβ'
  have h2b : HasDerivAt (fun r : ℝ => deriv α r • β r)
      (deriv α 0 • β' 0 + deriv (deriv α) 0 • β 0) 0 :=
    (hα.differentiable_deriv_two 0).hasDerivAt.fun_smul (hβ 0)
  rw [(h2a.fun_add h2b).deriv]
  first | module

private theorem second_deriv_quad_term_at_zero {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    {B C : ℝ → MMat} (hB : ContDiff ℝ 2 B) (hC : ContDiff ℝ 2 C)
    (hB0 : B 0 = 0) (hC0 : C 0 = 0) :
    deriv (deriv fun r : ℝ => γ r • (B r * C r)) 0 =
      γ 0 • ((2 : ℝ) • (deriv B 0 * deriv C 0)) := by
  let P : ℝ → MMat := fun r => B r * C r
  let P' : ℝ → MMat := fun r => deriv B r * C r + B r * deriv C r
  have hP : ∀ r : ℝ, HasDerivAt P (P' r) r := fun r =>
    hasDerivAt_matrix_mul (hB.differentiable two_ne_zero r).hasDerivAt
      (hC.differentiable two_ne_zero r).hasDerivAt
  have hP'0 : HasDerivAt P' ((2 : ℝ) • (deriv B 0 * deriv C 0)) 0 := by
    have h1 := hasDerivAt_matrix_mul (hB.differentiable_deriv_two 0).hasDerivAt
      (hC.differentiable two_ne_zero 0).hasDerivAt
    have h2 := hasDerivAt_matrix_mul (hB.differentiable two_ne_zero 0).hasDerivAt
      (hC.differentiable_deriv_two 0).hasDerivAt
    have hsum := h1.fun_add h2
    have hval :
        deriv (deriv B) 0 * C 0 + deriv B 0 * deriv C 0 +
          (deriv B 0 * deriv C 0 + B 0 * deriv (deriv C) 0) =
          (2 : ℝ) • (deriv B 0 * deriv C 0) := by
      rw [hB0, hC0, mul_zero, zero_mul, zero_add, add_zero]
      first | module
    rw [hval] at hsum
    exact hsum
  have hP0 : P 0 = 0 := by simp only [P, hB0, zero_mul]
  have hP'0_val : P' 0 = 0 := by simp only [P', hB0, hC0, mul_zero, zero_mul, add_zero]
  have hres := second_deriv_smul_at_zero hγ hP hP'0
  simpa only [P, hP0, hP'0_val, smul_zero, add_zero, zero_add] using hres

private theorem second_deriv_add
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : ℝ → E} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    deriv (deriv fun r : ℝ => u r + v r) 0 = deriv (deriv u) 0 + deriv (deriv v) 0 := by
  have h1 : deriv (fun r : ℝ => u r + v r) = fun r : ℝ => deriv u r + deriv v r :=
    funext fun r =>
      ((hu.differentiable two_ne_zero r).hasDerivAt.fun_add
        (hv.differentiable two_ne_zero r).hasDerivAt).deriv
  rw [h1]
  exact ((hu.differentiable_deriv_two 0).hasDerivAt.fun_add
    (hv.differentiable_deriv_two 0).hasDerivAt).deriv

private theorem second_deriv_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : ℝ → E} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    deriv (deriv fun r : ℝ => u r - v r) 0 = deriv (deriv u) 0 - deriv (deriv v) 0 := by
  have h1 : deriv (fun r : ℝ => u r - v r) = fun r : ℝ => deriv u r - deriv v r :=
    funext fun r =>
      ((hu.differentiable two_ne_zero r).hasDerivAt.fun_sub
        (hv.differentiable two_ne_zero r).hasDerivAt).deriv
  rw [h1]
  exact ((hu.differentiable_deriv_two 0).hasDerivAt.fun_sub
    (hv.differentiable_deriv_two 0).hasDerivAt).deriv

private theorem second_deriv_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {u : ι → ℝ → E} (hu : ∀ i ∈ s, ContDiff ℝ 2 (u i)) :
    deriv (deriv fun r : ℝ => ∑ i ∈ s, u i r) 0 = ∑ i ∈ s, deriv (deriv (u i)) 0 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [deriv_const']
    exact deriv_const 0 (0 : E)
  | @insert a t hat ih =>
    have ha : ContDiff ℝ 2 (u a) := hu a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, ContDiff ℝ 2 (u i) := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have htsum : ContDiff ℝ 2 (fun r : ℝ => ∑ i ∈ t, u i r) := ContDiff.sum ht
    have hfun : (fun r : ℝ => ∑ i ∈ insert a t, u i r) =
        fun r : ℝ => u a r + ∑ i ∈ t, u i r :=
      funext fun r => Finset.sum_insert hat
    rw [hfun, second_deriv_add ha htsum, ih ht, Finset.sum_insert hat]

private theorem second_deriv_smul_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ → ℝ} (hα : ContDiff ℝ 2 α) (m : E) :
    deriv (deriv fun r : ℝ => α r • m) 0 = deriv (deriv α) 0 • m := by
  have h1 : deriv (fun r : ℝ => α r • m) = fun r : ℝ => deriv α r • m :=
    funext fun r => ((hα.differentiable two_ne_zero r).hasDerivAt.smul_const m).deriv
  rw [h1]
  exact ((hα.differentiable_deriv_two 0).hasDerivAt.smul_const m).deriv

private theorem kronecker_mul_kronecker (A₁ A₂ : SMat) (B₁ B₂ : KMat) :
    Matrix.kronecker A₁ B₁ * Matrix.kronecker A₂ B₂ =
      Matrix.kronecker (A₁ * A₂) (B₁ * B₂) :=
  (Matrix.mul_kronecker_mul A₁ A₂ B₁ B₂).symm

private theorem trace_kronecker_eq (A : SMat) (B : KMat) :
    Matrix.trace (Matrix.kronecker A B) = Matrix.trace A * Matrix.trace B :=
  Matrix.trace_kronecker A B

private theorem one_eq_kronecker : (1 : MMat) = Matrix.kronecker (1 : SMat) (1 : KMat) :=
  Matrix.one_kronecker_one.symm

theorem radial_transport_integral_unique :
  let M := Matrix ((Fin 2 ⊕ Fin 2) × Fin 2) ((Fin 2 ⊕ Fin 2) × Fin 2) ℂ;
  ∀ (j : ℕ) (f : ℝ → M), 0 < j → ContDiff ℝ 1 f →
    let U := fun r : ℝ => -(∫ s in (0 : ℝ)..1, (s ^ (j - 1)) • f (s * r));
    ContDiff ℝ 1 U ∧ U 0 = - ((1 / (j : ℝ)) • f 0) ∧
    (∀ r : ℝ, r • deriv U r + (j : ℝ) • U r = -f r) ∧
    (∀ W : ℝ → M, ContDiff ℝ 1 W →
      (∀ r : ℝ, r • deriv W r + (j : ℝ) • W r = -f r) → W = U) := by
  intro _M j f hj hf
  exact radial_transport_integral_unique_general (E := MMat) j f hj hf

theorem radial_filtered_second_diagonal_jet :
  let X := EuclideanSpace ℝ (Fin 4);
  let M := Matrix ((Fin 2 ⊕ Fin 2) × Fin 2) ((Fin 2 ⊕ Fin 2) × Fin 2) ℂ;
  let ray := fun (i : Fin 4) (r : ℝ) => EuclideanSpace.single i r;
  let lap := fun (g : X → M) => ∑ i : Fin 4, deriv (deriv (fun r => g (ray i r))) 0;
  ∀ (a q : X → ℝ) (g : Fin 4 → Fin 4 → X → ℝ)
    (A : Fin 4 → X → M) (L V : X → M),
    ContDiff ℝ 2 a → ContDiff ℝ 2 q →
    (∀ i j, ContDiff ℝ 2 (g i j)) → (∀ i, ContDiff ℝ 2 (A i)) →
    ContDiff ℝ 2 L → ContDiff ℝ 2 V →
    a 0 = 1 → q 0 = 2 → (∀ i, deriv (fun r => a (ray i r)) 0 = 0) →
    (∑ i : Fin 4, deriv (deriv (fun r => a (ray i r))) 0) = 2 →
    (∀ i j, g i j 0 = if i = j then 1 else 0) →
    (∀ i, A i 0 = 0) → L 0 = 0 →
    let Q := fun p : X => ∑ i : Fin 4, ∑ j : Fin 4, g i j p • (A i p * A j p);
    let f := fun p : X => q p • (1 : M) + L p + Q p - V p;
    let U1 := fun p : X => a p • ∫ s in (0 : ℝ)..1, f (s • p);
    let U2 := (1 / 2 : ℝ) • lap U1 - (1 / 2 : ℝ) • (V 0 * U1 0);
    let Ω := fun a i : Fin 4 => (2 : ℝ) • deriv (fun r => A i (ray a r)) 0;
    let C := 2 + (1 / 6 : ℝ) * (∑ i : Fin 4, deriv (deriv (fun r => q (ray i r))) 0);
    U1 0 = (2 : ℝ) • (1 : M) - V 0 ∧
    lap Q = (1 / 2 : ℝ) • (∑ a : Fin 4, ∑ i : Fin 4, Ω a i * Ω a i) ∧
    U2 = (1 / 2 : ℝ) • (V 0 * V 0) - (2 : ℝ) • V 0 -
      (1 / 6 : ℝ) • lap V + (1 / 12 : ℝ) • (∑ a : Fin 4, ∑ i : Fin 4, Ω a i * Ω a i) +
      C • (1 : M) + (1 / 6 : ℝ) • lap L := by
  intro X M ray lap a q g A L V ha hq hg hA hL hV ha0 hq0 hda0 hlap_a hg0 hA0 hL0 Q f U1 U2 Ω C
  have hray_smul : ∀ (k : Fin 4) (r : ℝ), ray k r = r • EuclideanSpace.single k (1 : ℝ) := by
    intro k r
    ext i
    simp [ray]
  have hray_contDiff : ∀ k : Fin 4, ContDiff ℝ 2 (ray k) := by
    intro k
    have heq : ray k = fun r : ℝ => r • EuclideanSpace.single k (1 : ℝ) := funext (hray_smul k)
    rw [heq]
    exact contDiff_id.smul contDiff_const
  have hray_scale : ∀ (k : Fin 4) (s r : ℝ), s • ray k r = ray k (s * r) := by
    intro k s r
    ext i
    simp [ray]
  have hray_zero : ∀ k : Fin 4, ray k 0 = 0 := by
    intro k
    ext i
    simp [ray]
  have hQ0 : Q 0 = 0 := by
    simp [Q, hA0]
  have hf0 : f 0 = (2 : ℝ) • (1 : M) - V 0 := by
    simp only [f, hq0, hL0, hQ0, add_zero]
  have hU1_0 : U1 0 = (2 : ℝ) • (1 : M) - V 0 := by
    dsimp only [U1]
    simp only [ha0, smul_zero, intervalIntegral.integral_const, sub_zero, one_smul, hf0]
  have hQ_contDiff : ContDiff ℝ 2 Q := by
    refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
    exact (hg i j).smul (contDiff_matrix_mul (hA i) (hA j))
  have hf_contDiff : ContDiff ℝ 2 f :=
    (((hq.smul contDiff_const).add hL).add hQ_contDiff).sub hV
  have hlapQ_ray : ∀ k : Fin 4,
      deriv (deriv fun r : ℝ => Q (ray k r)) 0 =
        (1 / 2 : ℝ) • ∑ i : Fin 4, Ω k i * Ω k i := by
    intro k
    have hcd : ∀ i j : Fin 4,
        ContDiff ℝ 2 (fun r : ℝ => g i j (ray k r) • (A i (ray k r) * A j (ray k r))) := by
      intro i j
      exact ((hg i j).comp (hray_contDiff k)).smul
        (contDiff_matrix_mul ((hA i).comp (hray_contDiff k)) ((hA j).comp (hray_contDiff k)))
    have hsum1 :
        deriv (deriv fun r : ℝ => Q (ray k r)) 0 =
          ∑ i : Fin 4, deriv (deriv fun r : ℝ =>
            ∑ j : Fin 4, g i j (ray k r) • (A i (ray k r) * A j (ray k r))) 0 :=
      second_deriv_sum Finset.univ fun i _ => ContDiff.sum fun j _ => hcd i j
    rw [hsum1]
    have hsum2 : ∀ i : Fin 4,
        deriv (deriv fun r : ℝ =>
          ∑ j : Fin 4, g i j (ray k r) • (A i (ray k r) * A j (ray k r))) 0 =
          (1 / 2 : ℝ) • (Ω k i * Ω k i) := by
      intro i
      rw [second_deriv_sum Finset.univ fun j _ => hcd i j]
      have hterm : ∀ j : Fin 4,
          deriv (deriv fun r : ℝ => g i j (ray k r) • (A i (ray k r) * A j (ray k r))) 0 =
            if i = j then (1 / 2 : ℝ) • (Ω k i * Ω k i) else 0 := by
        intro j
        have hqterm := second_deriv_quad_term_at_zero
          ((hg i j).comp (hray_contDiff k))
          ((hA i).comp (hray_contDiff k))
          ((hA j).comp (hray_contDiff k))
          (by dsimp only [Function.comp_apply]; rw [hray_zero k]; exact hA0 i)
          (by dsimp only [Function.comp_apply]; rw [hray_zero k]; exact hA0 j)
        dsimp only [Function.comp_def] at hqterm
        rw [hqterm, hray_zero k, hg0 i j]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, Ω, smul_mul_assoc, mul_smul_comm, smul_smul]
          norm_num
        · simp only [hij, ↓reduceIte, zero_smul]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [hsum2, ← Finset.smul_sum]
  have hlapQ : lap Q = (1 / 2 : ℝ) • (∑ k : Fin 4, ∑ i : Fin 4, Ω k i * Ω k i) := by
    dsimp only [lap]
    simp_rw [hlapQ_ray, ← Finset.smul_sum]
  have hlapf : lap f =
      (∑ k : Fin 4, deriv (deriv fun r : ℝ => q (ray k r)) 0) • (1 : M) +
        lap L + lap Q - lap V := by
    have hray_f : ∀ k : Fin 4,
        deriv (deriv fun r : ℝ => f (ray k r)) 0 =
          deriv (deriv fun r : ℝ => q (ray k r)) 0 • (1 : M) +
            deriv (deriv fun r : ℝ => L (ray k r)) 0 +
            deriv (deriv fun r : ℝ => Q (ray k r)) 0 -
            deriv (deriv fun r : ℝ => V (ray k r)) 0 := by
      intro k
      have hqk : ContDiff ℝ 2 (fun r : ℝ => q (ray k r)) := hq.comp (hray_contDiff k)
      have hq1k : ContDiff ℝ 2 (fun r : ℝ => q (ray k r) • (1 : M)) := hqk.smul contDiff_const
      have hLk : ContDiff ℝ 2 (fun r : ℝ => L (ray k r)) := hL.comp (hray_contDiff k)
      have hQk : ContDiff ℝ 2 (fun r : ℝ => Q (ray k r)) := hQ_contDiff.comp (hray_contDiff k)
      have hVk : ContDiff ℝ 2 (fun r : ℝ => V (ray k r)) := hV.comp (hray_contDiff k)
      change deriv (deriv fun r : ℝ =>
        (q (ray k r) • (1 : M) + L (ray k r) + Q (ray k r)) - V (ray k r)) 0 = _
      rw [second_deriv_sub ((hq1k.add hLk).add hQk) hVk,
        second_deriv_add (hq1k.add hLk) hQk,
        second_deriv_add hq1k hLk,
        second_deriv_smul_const hqk (1 : M)]
    dsimp only [lap]
    simp_rw [hray_f, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_smul]
  have hlapU1 : lap U1 = (2 : ℝ) • f 0 + (1 / 3 : ℝ) • lap f := by
    have hray_U1 : ∀ k : Fin 4,
        deriv (deriv fun r : ℝ => U1 (ray k r)) 0 =
          deriv (deriv fun r : ℝ => a (ray k r)) 0 • f 0 +
            (1 / 3 : ℝ) • deriv (deriv fun r : ℝ => f (ray k r)) 0 := by
      intro k
      have hak : ContDiff ℝ 2 (fun r : ℝ => a (ray k r)) := ha.comp (hray_contDiff k)
      have hfk : ContDiff ℝ 2 (fun r : ℝ => f (ray k r)) := hf_contDiff.comp (hray_contDiff k)
      obtain ⟨hI0, hI1, hI2⟩ := second_deriv_average_at_zero hfk
      dsimp only at hI0
      have hU1_eq : (fun r : ℝ => U1 (ray k r)) =
          fun r : ℝ => a (ray k r) • ∫ s in (0 : ℝ)..1, f (ray k (s * r)) := by
        funext r
        dsimp only [U1]
        congr 1
        refine intervalIntegral.integral_congr fun s _ => ?_
        rw [hray_scale k s r]
      rw [hU1_eq]
      have hsm := second_deriv_smul_at_zero hak hI1
        (by
          have hd : deriv (fun r : ℝ => ∫ s in (0 : ℝ)..1, f (ray k (s * r))) =
              fun r : ℝ => ∫ s in (0 : ℝ)..1, s • deriv (fun t : ℝ => f (ray k t)) (s * r) :=
            funext fun r => (hI1 r).deriv
          rwa [hd] at hI2)
      rw [hsm, hray_zero k, ha0, hda0 k, hI0, hray_zero k]
      simp only [zero_smul, smul_zero, add_zero, one_smul]
    dsimp only [lap]
    simp_rw [hray_U1, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum, hlap_a]
  have hU2_eq : U2 = (1 / 2 : ℝ) • (V 0 * V 0) - (2 : ℝ) • V 0 -
      (1 / 6 : ℝ) • lap V + (1 / 12 : ℝ) • (∑ k : Fin 4, ∑ i : Fin 4, Ω k i * Ω k i) +
      C • (1 : M) + (1 / 6 : ℝ) • lap L := by
    dsimp only [U2, C]
    rw [hlapU1, hlapf, hlapQ, hf0, hU1_0, mul_sub, mul_smul_comm, mul_one]
    first | module
  exact ⟨hU1_0, hlapQ, hU2_eq⟩

theorem native_identity_heat_clifford_trace :
  let K := Matrix (Fin 2) (Fin 2) ℂ;
  let M := Matrix ((Fin 2 ⊕ Fin 2) × Fin 2) ((Fin 2 ⊕ Fin 2) × Fin 2) ℂ;
  ∀ (p : S4NativeClifford.S4) (e : Fin 4 → TangentSpace (𝓡 4) p),
    (∀ i j, S4StereographicMetric.roundInner p (e i) (e j) = if i = j then 1 else 0) →
    ∀ F : Fin 4 → Fin 4 → K, (∀ i j, F i j = - F j i) →
    let c := fun i : Fin 4 => S4NativeClifford.nativeClifford p (e i);
    let grade := Matrix.kronecker (-(c 0 * c 1 * c 2 * c 3)) (1 : K);
    let str := fun T : M => Matrix.trace (grade * T);
    let Ω := fun i j : Fin 4 =>
      (if i = j then (0 : M) else (-1 / 2 : ℂ) • Matrix.kronecker (c i * c j) (1 : K)) +
        Matrix.kronecker 1 (F i j);
    let E := ∑ i : Fin 4, ∑ j : Fin 4,
      if i < j then Matrix.kronecker (c i * c j) (F i j) else (0 : M);
    let V := (3 : ℂ) • (1 : M) + E;
    let wedge := (2 : ℂ) * Matrix.trace
      (F 0 1 * F 2 3 - F 0 2 * F 1 3 + F 0 3 * F 1 2);
    str 1 = 0 ∧ (∀ i j : Fin 4, str (Matrix.kronecker (c i * c j) (1 : K)) = 0) ∧
    str V = 0 ∧ (∀ i j, str (Ω i j * Ω i j) = 0) ∧
    str (E * E) = -4 * wedge ∧
    str ((1 / 2 : ℝ) • (V * V)) = -2 * wedge := by
  intro K M p e he F _hF c grade str Ω E V wedge
  have hc_sq : ∀ i : Fin 4, c i * c i = -(1 : SMat) := by
    intro i
    have h := (S4NativeClifford.native_clifford_contract.2.1 p (e i) (e i)).1
    change c i * c i + c i * c i = ((-2 : ℂ) * (S4StereographicMetric.roundInner p (e i) (e i) : ℂ)) • (1 : SMat) at h
    rw [he i i] at h
    simp only [↓reduceIte, Complex.ofReal_one, mul_one] at h
    calc
      c i * c i = (1 / 2 : ℂ) • (c i * c i + c i * c i) := by module
      _ = (1 / 2 : ℂ) • ((-2 : ℂ) • (1 : SMat)) := by rw [h]
      _ = -(1 : SMat) := by
        rw [smul_smul]
        norm_num
  have hc_anti : ∀ i j : Fin 4, i ≠ j → c i * c j = -(c j * c i) := by
    intro i j hij
    have h := (S4NativeClifford.native_clifford_contract.2.1 p (e i) (e j)).1
    change c i * c j + c j * c i = ((-2 : ℂ) * (S4StereographicMetric.roundInner p (e i) (e j) : ℂ)) • (1 : SMat) at h
    rw [he i j] at h
    simp only [hij, ↓reduceIte, Complex.ofReal_zero, mul_zero, zero_smul] at h
    exact eq_neg_of_add_eq_zero_left h
  have h10 : c 1 * c 0 = -(c 0 * c 1) := hc_anti 1 0 (by decide)
  have h20 : c 2 * c 0 = -(c 0 * c 2) := hc_anti 2 0 (by decide)
  have h30 : c 3 * c 0 = -(c 0 * c 3) := hc_anti 3 0 (by decide)
  have h21 : c 2 * c 1 = -(c 1 * c 2) := hc_anti 2 1 (by decide)
  have h31 : c 3 * c 1 = -(c 1 * c 3) := hc_anti 3 1 (by decide)
  have h32 : c 3 * c 2 = -(c 2 * c 3) := hc_anti 3 2 (by decide)
  let Γ : SMat := -(c 0 * c 1 * c 2 * c 3)
  have h0123_sq : (c 0 * c 1 * c 2 * c 3) * (c 0 * c 1 * c 2 * c 3) = 1 := by
    calc
      (c 0 * c 1 * c 2 * c 3) * (c 0 * c 1 * c 2 * c 3)
          = c 0 * c 1 * c 2 * (c 3 * c 0) * c 1 * c 2 * c 3 := by noncomm_ring
      _ = -(c 0 * c 1 * (c 2 * c 0) * c 3 * c 1 * c 2 * c 3) := by rw [h30]; noncomm_ring
      _ = c 0 * (c 1 * c 0) * c 2 * c 3 * c 1 * c 2 * c 3 := by rw [h20]; noncomm_ring
      _ = -((c 0 * c 0) * c 1 * c 2 * (c 3 * c 1) * c 2 * c 3) := by rw [h10]; noncomm_ring
      _ = -(c 1 * (c 2 * c 1) * c 3 * c 2 * c 3) := by rw [hc_sq 0, h31]; noncomm_ring
      _ = (c 1 * c 1) * c 2 * (c 3 * c 2) * c 3 := by rw [h21]; noncomm_ring
      _ = (c 2 * c 2) * (c 3 * c 3) := by rw [hc_sq 1, h32]; noncomm_ring
      _ = 1 := by rw [hc_sq 2, hc_sq 3]; noncomm_ring
  have hΓ_anti : ∀ i : Fin 4, Γ * c i = -(c i * Γ) := by
    intro i
    dsimp only [Γ]
    fin_cases i
    · calc
        -(c 0 * c 1 * c 2 * c 3) * c 0 = -(c 0 * c 1 * c 2 * (c 3 * c 0)) := by noncomm_ring
        _ = c 0 * c 1 * (c 2 * c 0) * c 3 := by rw [h30]; noncomm_ring
        _ = -(c 0 * (c 1 * c 0) * c 2 * c 3) := by rw [h20]; noncomm_ring
        _ = -(c 0 * -(c 0 * c 1 * c 2 * c 3)) := by rw [h10]; noncomm_ring
    · calc
        -(c 0 * c 1 * c 2 * c 3) * c 1 = -(c 0 * c 1 * c 2 * (c 3 * c 1)) := by noncomm_ring
        _ = c 0 * c 1 * (c 2 * c 1) * c 3 := by rw [h31]; noncomm_ring
        _ = -((c 0 * c 1) * c 1 * c 2 * c 3) := by rw [h21]; noncomm_ring
        _ = -(c 1 * -(c 0 * c 1 * c 2 * c 3)) := by
          have hstep : c 1 * (c 0 * c 1 * c 2 * c 3) = (c 1 * c 0) * c 1 * c 2 * c 3 := by noncomm_ring
          rw [mul_neg, hstep, h10]
          noncomm_ring
    · calc
        -(c 0 * c 1 * c 2 * c 3) * c 2 = -(c 0 * c 1 * c 2 * (c 3 * c 2)) := by noncomm_ring
        _ = c 0 * (c 1 * c 2) * c 2 * c 3 := by rw [h32]; noncomm_ring
        _ = -((c 0 * c 2) * c 1 * c 2 * c 3) := by
          have h12 : c 1 * c 2 = -(c 2 * c 1) := hc_anti 1 2 (by decide)
          rw [h12]; noncomm_ring
        _ = -(c 2 * -(c 0 * c 1 * c 2 * c 3)) := by
          have h02 : c 0 * c 2 = -(c 2 * c 0) := hc_anti 0 2 (by decide)
          rw [h02]; noncomm_ring
    · calc
        -(c 0 * c 1 * c 2 * c 3) * c 3 = -(c 0 * c 1 * (c 2 * c 3) * c 3) := by noncomm_ring
        _ = c 0 * (c 1 * c 3) * c 2 * c 3 := by
          have h23 : c 2 * c 3 = -(c 3 * c 2) := hc_anti 2 3 (by decide)
          rw [h23]; noncomm_ring
        _ = -((c 0 * c 3) * c 1 * c 2 * c 3) := by
          have h13 : c 1 * c 3 = -(c 3 * c 1) := hc_anti 1 3 (by decide)
          rw [h13]; noncomm_ring
        _ = -(c 3 * -(c 0 * c 1 * c 2 * c 3)) := by
          have h03 : c 0 * c 3 = -(c 3 * c 0) := hc_anti 0 3 (by decide)
          rw [h03]; noncomm_ring
  have hΓ_trace : Matrix.trace Γ = 0 := by
    have htr : Matrix.trace Γ = -Matrix.trace Γ := by
      have hc0Γ : c 0 * Γ = -(Γ * c 0) := by rw [hΓ_anti 0, neg_neg]
      calc
        Matrix.trace Γ = -Matrix.trace (c 0 * (c 0 * Γ)) := by
          conv_rhs => rw [← mul_assoc, hc_sq 0, neg_mul, one_mul, Matrix.trace_neg, neg_neg]
        _ = -Matrix.trace ((c 0 * Γ) * c 0) := by rw [Matrix.trace_mul_comm]
        _ = Matrix.trace (Γ * (c 0 * c 0)) := by
          rw [hc0Γ, neg_mul, Matrix.trace_neg, neg_neg, mul_assoc]
        _ = -Matrix.trace Γ := by rw [hc_sq 0, mul_neg, mul_one, Matrix.trace_neg]
    have h2 : (2 : ℂ) * Matrix.trace Γ = 0 := by linear_combination htr
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hΓ_pair_trace : ∀ i j : Fin 4, Matrix.trace (Γ * (c i * c j)) = 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [hc_sq i, mul_neg, mul_one, Matrix.trace_neg, hΓ_trace, neg_zero]
    · have ⟨k, hki, hkj⟩ : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
        fin_cases i <;> fin_cases j <;>
          first
          | exact ⟨0, by decide, by decide⟩
          | exact ⟨1, by decide, by decide⟩
          | exact ⟨2, by decide, by decide⟩
      have hcomm : c k * (Γ * (c i * c j)) = -((Γ * (c i * c j)) * c k) := by
        have h1 : c k * Γ = -(Γ * c k) := by rw [hΓ_anti k, neg_neg]
        have h2 : c k * c i = -(c i * c k) := hc_anti k i hki
        have h3 : c k * c j = -(c j * c k) := hc_anti k j hkj
        calc
          c k * (Γ * (c i * c j)) = (c k * Γ) * c i * c j := by noncomm_ring
          _ = -(Γ * (c k * c i) * c j) := by rw [h1]; noncomm_ring
          _ = Γ * c i * (c k * c j) := by rw [h2]; noncomm_ring
          _ = -((Γ * (c i * c j)) * c k) := by rw [h3]; noncomm_ring
      have htr : Matrix.trace (Γ * (c i * c j)) = -Matrix.trace (Γ * (c i * c j)) := by
        calc
          Matrix.trace (Γ * (c i * c j))
              = -Matrix.trace (c k * (c k * (Γ * (c i * c j)))) := by
                conv_rhs => rw [← mul_assoc, hc_sq k, neg_mul, one_mul, Matrix.trace_neg, neg_neg]
          _ = -Matrix.trace ((c k * (Γ * (c i * c j))) * c k) := by rw [Matrix.trace_mul_comm]
          _ = Matrix.trace ((Γ * (c i * c j)) * (c k * c k)) := by
                rw [hcomm, neg_mul, Matrix.trace_neg, neg_neg, mul_assoc]
          _ = -Matrix.trace (Γ * (c i * c j)) := by rw [hc_sq k, mul_neg, mul_one, Matrix.trace_neg]
      have h2 : (2 : ℂ) * Matrix.trace (Γ * (c i * c j)) = 0 := by linear_combination htr
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hΓ_four : Matrix.trace (Γ * (c 0 * c 1 * c 2 * c 3)) = -4 := by
    have hprod : Γ * (c 0 * c 1 * c 2 * c 3) = -(1 : SMat) := by
      dsimp only [Γ]
      rw [neg_mul, h0123_sq]
    rw [hprod, Matrix.trace_neg, Matrix.trace_one]
    norm_num
  have hstr_add : ∀ X Y : M, str (X + Y) = str X + str Y := fun X Y => by
    simp only [str, mul_add, Matrix.trace_add]
  have hstr_smulC : ∀ (z : ℂ) (X : M), str (z • X) = z * str X := fun z X => by
    simp only [str, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
  have hstr_smulR : ∀ (r : ℝ) (X : M), str (r • X) = (r : ℂ) * str X := fun r X => by
    simp only [str, mul_smul_comm, Matrix.trace_smul, Complex.real_smul]
  have hstr_kron : ∀ (A : SMat) (B : K),
      str (Matrix.kronecker A B) = Matrix.trace (Γ * A) * Matrix.trace B := fun A B => by
    change Matrix.trace (Matrix.kronecker Γ (1 : K) * Matrix.kronecker A B) = _
    rw [kronecker_mul_kronecker, one_mul, trace_kronecker_eq]
  have hstr_kron_mul : ∀ (A₁ A₂ : SMat) (B₁ B₂ : K),
      str (Matrix.kronecker A₁ B₁ * Matrix.kronecker A₂ B₂) =
        Matrix.trace (Γ * (A₁ * A₂)) * Matrix.trace (B₁ * B₂) := fun A₁ A₂ B₁ B₂ => by
    rw [kronecker_mul_kronecker, hstr_kron]
  have hstr_one : str 1 = 0 := by
    rw [one_eq_kronecker, hstr_kron, mul_one, hΓ_trace, zero_mul]
  have hstr_pair : ∀ i j : Fin 4, str (Matrix.kronecker (c i * c j) (1 : K)) = 0 := fun i j => by
    rw [hstr_kron, hΓ_pair_trace i j, zero_mul]
  have hstr_E : str E = 0 := by
    have hE_sum : str E = ∑ i : Fin 4, ∑ j : Fin 4,
        str (if i < j then Matrix.kronecker (c i * c j) (F i j) else (0 : M)) := by
      simp only [E, str, Finset.mul_sum, Matrix.trace_sum]
    rw [hE_sum]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte, hstr_kron, hΓ_pair_trace i j, zero_mul]
    · simp only [hij, ↓reduceIte, str, mul_zero, Matrix.trace_zero]
  have hstr_V : str V = 0 := by
    dsimp only [V]
    rw [hstr_add, hstr_smulC, hstr_one, hstr_E, mul_zero, add_zero]
  have hstr_Ω_sq : ∀ i j : Fin 4, str (Ω i j * Ω i j) = 0 := by
    intro i j
    dsimp only [Ω]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, zero_add, hstr_kron_mul, mul_one, hΓ_trace, zero_mul]
    · simp only [hij, ↓reduceIte]
      have hsq_ij : (c i * c j) * (c i * c j) = -(1 : SMat) := by
        calc
          (c i * c j) * (c i * c j) = c i * (c j * c i) * c j := by noncomm_ring
          _ = -((c i * c i) * (c j * c j)) := by rw [hc_anti j i (Ne.symm hij)]; noncomm_ring
          _ = -(1 : SMat) := by rw [hc_sq i, hc_sq j]; noncomm_ring
      rw [add_mul, mul_add, mul_add, hstr_add, hstr_add, hstr_add]
      rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        hstr_smulC, hstr_smulC, hstr_smulC, hstr_smulC]
      rw [hstr_kron_mul, hstr_kron_mul, hstr_kron_mul, hstr_kron_mul]
      simp only [hsq_ij, mul_neg, mul_one, one_mul, Matrix.trace_neg, hΓ_trace, neg_zero,
        hΓ_pair_trace, zero_mul, mul_zero, add_zero]
  have h_ov_ll : ∀ {a b d : Fin 4}, a ≠ b →
      Matrix.trace (Γ * ((c a * c b) * (c a * c d))) = 0 := by
    intro a b d hab
    have hprod : (c a * c b) * (c a * c d) = c b * c d := by
      calc
        (c a * c b) * (c a * c d) = c a * (c b * c a) * c d := by noncomm_ring
        _ = -((c a * c a) * c b * c d) := by rw [hc_anti b a hab.symm]; noncomm_ring
        _ = c b * c d := by rw [hc_sq a]; noncomm_ring
    rw [hprod, hΓ_pair_trace]
  have h_ov_rl : ∀ {a b d : Fin 4},
      Matrix.trace (Γ * ((c a * c b) * (c b * c d))) = 0 := by
    intro a b d
    have hprod : (c a * c b) * (c b * c d) = -(c a * c d) := by
      calc
        (c a * c b) * (c b * c d) = c a * (c b * c b) * c d := by noncomm_ring
        _ = -(c a * c d) := by rw [hc_sq b]; noncomm_ring
    rw [hprod, mul_neg, Matrix.trace_neg, hΓ_pair_trace, neg_zero]
  have h_ov_lr : ∀ {a b d : Fin 4}, a ≠ b →
      Matrix.trace (Γ * ((c a * c b) * (c d * c a))) = 0 := by
    intro a b d hab
    by_cases had : a = d
    · subst had; exact h_ov_ll hab
    · rw [hc_anti d a (Ne.symm had), mul_neg, mul_neg, Matrix.trace_neg, h_ov_ll hab, neg_zero]
  have h_ov_rr : ∀ {a b d : Fin 4},
      Matrix.trace (Γ * ((c a * c b) * (c d * c b))) = 0 := by
    intro a b d
    by_cases hbd : b = d
    · subst hbd
      rw [hc_sq b, mul_neg, mul_one, mul_neg, Matrix.trace_neg, hΓ_pair_trace, neg_zero]
    · rw [hc_anti d b (Ne.symm hbd), mul_neg, mul_neg, Matrix.trace_neg, h_ov_rl, neg_zero]
  have hd01_23 : Matrix.trace (Γ * ((c 0 * c 1) * (c 2 * c 3))) = -4 := by
    simpa only [mul_assoc] using hΓ_four
  have hd23_01 : Matrix.trace (Γ * ((c 2 * c 3) * (c 0 * c 1))) = -4 := by
    have hprod : (c 2 * c 3) * (c 0 * c 1) = c 0 * c 1 * c 2 * c 3 := by
      calc
        (c 2 * c 3) * (c 0 * c 1) = c 2 * (c 3 * c 0) * c 1 := by noncomm_ring
        _ = -((c 2 * c 0) * (c 3 * c 1)) := by rw [h30]; noncomm_ring
        _ = -(c 0 * (c 2 * c 1) * c 3) := by rw [h20, h31]; noncomm_ring
        _ = c 0 * c 1 * c 2 * c 3 := by rw [h21]; noncomm_ring
    rw [hprod, hΓ_four]
  have hd02_13 : Matrix.trace (Γ * ((c 0 * c 2) * (c 1 * c 3))) = 4 := by
    have hprod : (c 0 * c 2) * (c 1 * c 3) = -(c 0 * c 1 * c 2 * c 3) := by
      calc
        (c 0 * c 2) * (c 1 * c 3) = c 0 * (c 2 * c 1) * c 3 := by noncomm_ring
        _ = -(c 0 * c 1 * c 2 * c 3) := by rw [h21]; noncomm_ring
    rw [hprod, mul_neg, Matrix.trace_neg, hΓ_four]
    norm_num
  have hd13_02 : Matrix.trace (Γ * ((c 1 * c 3) * (c 0 * c 2))) = 4 := by
    have hprod : (c 1 * c 3) * (c 0 * c 2) = -(c 0 * c 1 * c 2 * c 3) := by
      calc
        (c 1 * c 3) * (c 0 * c 2) = c 1 * (c 3 * c 0) * c 2 := by noncomm_ring
        _ = -((c 1 * c 0) * (c 3 * c 2)) := by rw [h30]; noncomm_ring
        _ = -(c 0 * c 1 * c 2 * c 3) := by rw [h10, h32]; noncomm_ring
    rw [hprod, mul_neg, Matrix.trace_neg, hΓ_four]
    norm_num
  have hd03_12 : Matrix.trace (Γ * ((c 0 * c 3) * (c 1 * c 2))) = -4 := by
    have hprod : (c 0 * c 3) * (c 1 * c 2) = c 0 * c 1 * c 2 * c 3 := by
      calc
        (c 0 * c 3) * (c 1 * c 2) = c 0 * (c 3 * c 1) * c 2 := by noncomm_ring
        _ = -(c 0 * c 1 * (c 3 * c 2)) := by rw [h31]; noncomm_ring
        _ = c 0 * c 1 * c 2 * c 3 := by rw [h32]; noncomm_ring
    rw [hprod, hΓ_four]
  have hd12_03 : Matrix.trace (Γ * ((c 1 * c 2) * (c 0 * c 3))) = -4 := by
    have hprod : (c 1 * c 2) * (c 0 * c 3) = c 0 * c 1 * c 2 * c 3 := by
      calc
        (c 1 * c 2) * (c 0 * c 3) = c 1 * (c 2 * c 0) * c 3 := by noncomm_ring
        _ = -((c 1 * c 0) * c 2 * c 3) := by rw [h20]; noncomm_ring
        _ = c 0 * c 1 * c 2 * c 3 := by rw [h10]; noncomm_ring
    rw [hprod, hΓ_four]
  have hE_eq : E =
      Matrix.kronecker (c 0 * c 1) (F 0 1) +
      Matrix.kronecker (c 0 * c 2) (F 0 2) +
      Matrix.kronecker (c 0 * c 3) (F 0 3) +
      Matrix.kronecker (c 1 * c 2) (F 1 2) +
      Matrix.kronecker (c 1 * c 3) (F 1 3) +
      Matrix.kronecker (c 2 * c 3) (F 2 3) := by
    dsimp only [E]
    simp only [Fin.sum_univ_four]
    norm_num
    abel
  have hrow01 : str (Matrix.kronecker (c 0 * c 1) (F 0 1) * E) =
      -4 * Matrix.trace (F 0 1 * F 2 3) := by
    rw [hE_eq]
    simp only [mul_add, hstr_add, hstr_kron_mul,
      h_ov_ll (by decide : (0 : Fin 4) ≠ 1), h_ov_rl, hd01_23, zero_mul, add_zero, zero_add]
  have hrow02 : str (Matrix.kronecker (c 0 * c 2) (F 0 2) * E) =
      4 * Matrix.trace (F 0 2 * F 1 3) := by
    rw [hE_eq]
    simp only [mul_add, hstr_add, hstr_kron_mul,
      h_ov_ll (by decide : (0 : Fin 4) ≠ 2), h_ov_rl, h_ov_rr, hd02_13, zero_mul, add_zero, zero_add]
  have hrow03 : str (Matrix.kronecker (c 0 * c 3) (F 0 3) * E) =
      -4 * Matrix.trace (F 0 3 * F 1 2) := by
    rw [hE_eq]
    simp only [mul_add, hstr_add, hstr_kron_mul,
      h_ov_ll (by decide : (0 : Fin 4) ≠ 3), h_ov_rr, hd03_12, zero_mul, add_zero, zero_add]
  have hrow12 : str (Matrix.kronecker (c 1 * c 2) (F 1 2) * E) =
      -4 * Matrix.trace (F 0 3 * F 1 2) := by
    rw [hE_eq]
    simp only [mul_add, hstr_add, hstr_kron_mul,
      h_ov_ll (by decide : (1 : Fin 4) ≠ 2), h_ov_lr (by decide : (1 : Fin 4) ≠ 2),
      h_ov_rl, h_ov_rr, hd12_03, zero_mul, add_zero, zero_add]
    rw [Matrix.trace_mul_comm]
  have hrow13 : str (Matrix.kronecker (c 1 * c 3) (F 1 3) * E) =
      4 * Matrix.trace (F 0 2 * F 1 3) := by
    rw [hE_eq]
    simp only [mul_add, hstr_add, hstr_kron_mul,
      h_ov_ll (by decide : (1 : Fin 4) ≠ 3), h_ov_lr (by decide : (1 : Fin 4) ≠ 3),
      h_ov_rr, hd13_02, zero_mul, add_zero, zero_add]
    rw [Matrix.trace_mul_comm]
  have hrow23 : str (Matrix.kronecker (c 2 * c 3) (F 2 3) * E) =
      -4 * Matrix.trace (F 0 1 * F 2 3) := by
    rw [hE_eq]
    simp only [mul_add, hstr_add, hstr_kron_mul,
      h_ov_ll (by decide : (2 : Fin 4) ≠ 3), h_ov_lr (by decide : (2 : Fin 4) ≠ 3),
      h_ov_rr, hd23_01, zero_mul, add_zero]
    rw [Matrix.trace_mul_comm]
  have hstr_EE : str (E * E) = -4 * wedge := by
    rw [congrArg (· * E) hE_eq]
    simp only [add_mul, hstr_add, hrow01, hrow02, hrow03, hrow12, hrow13, hrow23]
    dsimp only [wedge]
    rw [Matrix.trace_add, Matrix.trace_sub]
    ring
  have hstr_VV : str ((1 / 2 : ℝ) • (V * V)) = -2 * wedge := by
    rw [hstr_smulR]
    have hVV : V * V = (9 : ℂ) • (1 : M) + (6 : ℂ) • E + E * E := by
      dsimp only [V]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      first | module
    rw [hVV, hstr_add, hstr_add, hstr_smulC, hstr_smulC, hstr_one, hstr_E, hstr_EE]
    push_cast
    ring
  exact ⟨hstr_one, hstr_pair, hstr_V, hstr_Ω_sq, hstr_EE, hstr_VV⟩

theorem native_identity_heat_density :
  let K := Matrix (Fin 2) (Fin 2) ℂ;
  let M := Matrix ((Fin 2 ⊕ Fin 2) × Fin 2) ((Fin 2 ⊕ Fin 2) × Fin 2) ℂ;
  ∀ (p : S4NativeClifford.S4) (e : Fin 4 → TangentSpace (𝓡 4) p),
    (∀ i j, S4StereographicMetric.roundInner p (e i) (e j) = if i = j then 1 else 0) →
    ∀ F : Fin 4 → Fin 4 → K, (∀ i j, F i j = - F j i) →
    let c := fun i : Fin 4 => S4NativeClifford.nativeClifford p (e i);
    let grade := Matrix.kronecker (-(c 0 * c 1 * c 2 * c 3)) (1 : K);
    let str := fun T : M => Matrix.trace (grade * T);
    let Ω := fun i j : Fin 4 =>
      (if i = j then (0 : M) else (-1 / 2 : ℂ) • Matrix.kronecker (c i * c j) (1 : K)) +
        Matrix.kronecker 1 (F i j);
    let E := ∑ i : Fin 4, ∑ j : Fin 4,
      if i < j then Matrix.kronecker (c i * c j) (F i j) else (0 : M);
    let V := (3 : ℂ) • (1 : M) + E;
    let wedge := (2 : ℂ) * Matrix.trace
      (F 0 1 * F 2 3 - F 0 2 * F 1 3 + F 0 3 * F 1 2);
    ∀ (U0 U1 U2 LV LL : M) (C : ℝ),
      U0 = 1 → U1 = (2 : ℝ) • (1 : M) - V → str LV = 0 → str LL = 0 →
      U2 = (1 / 2 : ℝ) • (V * V) - (2 : ℝ) • V - (1 / 6 : ℝ) • LV +
        (1 / 12 : ℝ) • (∑ a : Fin 4, ∑ i : Fin 4, Ω a i * Ω a i) +
        C • (1 : M) + (1 / 6 : ℝ) • LL →
      str U0 = 0 ∧ str U1 = 0 ∧
        str U2 / ((4 * (Real.pi : ℂ)) ^ 2) = -wedge / (8 * (Real.pi : ℂ) ^ 2) := by
  intro K M p e he F hF c grade str Ω E V wedge U0 U1 U2 LV LL C hU0 hU1 hLV hLL hU2
  obtain ⟨hstr_one, _, hstr_V, hstr_Ω_sq, _, hstr_VV⟩ :=
    native_identity_heat_clifford_trace p e he F hF
  change str 1 = 0 at hstr_one
  change str V = 0 at hstr_V
  change ∀ i j : Fin 4, str (Ω i j * Ω i j) = 0 at hstr_Ω_sq
  change str ((1 / 2 : ℝ) • (V * V)) = -2 * wedge at hstr_VV
  have hstr_add : ∀ X Y : M, str (X + Y) = str X + str Y := fun X Y => by
    simp only [str, mul_add, Matrix.trace_add]
  have hstr_sub : ∀ X Y : M, str (X - Y) = str X - str Y := fun X Y => by
    simp only [str, mul_sub, Matrix.trace_sub]
  have hstr_smulR : ∀ (r : ℝ) (X : M), str (r • X) = (r : ℂ) * str X := fun r X => by
    simp only [str, mul_smul_comm, Matrix.trace_smul, Complex.real_smul]
  have hstr_U0 : str U0 = 0 := by
    rw [hU0]
    exact hstr_one
  have hstr_U1 : str U1 = 0 := by
    rw [hU1, hstr_sub, hstr_smulR, hstr_one, hstr_V]
    simp
  have hstr_Ω_sum : str (∑ a : Fin 4, ∑ i : Fin 4, Ω a i * Ω a i) = 0 := by
    have h : str (∑ a : Fin 4, ∑ i : Fin 4, Ω a i * Ω a i) =
        ∑ a : Fin 4, ∑ i : Fin 4, str (Ω a i * Ω a i) := by
      simp only [str, Finset.mul_sum, Matrix.trace_sum]
    rw [h]
    exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun i _ => hstr_Ω_sq a i
  have hstr_U2 : str U2 = -2 * wedge := by
    rw [hU2, hstr_add, hstr_add, hstr_add, hstr_sub, hstr_sub,
      hstr_VV, hstr_smulR, hstr_smulR, hstr_smulR, hstr_smulR, hstr_smulR,
      hstr_V, hLV, hstr_Ω_sum, hstr_one, hLL]
    ring
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdens : str U2 / ((4 * (Real.pi : ℂ)) ^ 2) = -wedge / (8 * (Real.pi : ℂ) ^ 2) := by
    rw [hstr_U2]
    field_simp [hpi]
    ring
  exact ⟨hstr_U0, hstr_U1, hdens⟩

end KnotHolonomy.ProofExecution20261113.S4IdentityFilteredHeatCoefficient
