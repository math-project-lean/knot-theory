import KnotHolonomy.ProofExecution20261113.OriginalVanishingDisplacementAtOneFreePointForcesZeroBaseVelocity
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Filter Function
open scoped Topology

open private scaled_difference_limit from KnotHolonomy.ProofExecution20261113.OriginalVanishingDisplacementAtOneFreePointForcesZeroBaseVelocity

namespace KnotHolonomy.ProofExecution20261113.OriginalPowersOfOneDifferentiableAffineStepHaveTheExactExponentialLimit

universe u

private theorem compare_powers
    {R : Type u} [NormedRing R] [NormOneClass R]
    (a b : R) (c : ℝ) (hc : 0 ≤ c)
    (ha : ‖a‖ ≤ Real.exp c) (hb : ‖b‖ ≤ Real.exp c) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * ‖a - b‖ * Real.exp c ^ n := by
  have he : 1 ≤ Real.exp c :=
    (le_add_of_nonneg_left hc).trans (Real.add_one_le_exp c)
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : a ^ n.succ - b ^ n.succ =
        (a ^ n - b ^ n) * a + b ^ n * (a - b) := by
      rw [pow_succ, pow_succ, sub_mul, mul_sub, sub_add_sub_cancel]
    have hpow : ‖b ^ n‖ ≤ Real.exp c ^ n :=
      (norm_pow_le b n).trans (pow_le_pow_left₀ (norm_nonneg _) hb n)
    have hfirst :
        ‖(a ^ n - b ^ n) * a‖ ≤ (n : ℝ) * ‖a - b‖ * Real.exp c ^ n * Real.exp c :=
      (norm_mul_le _ _).trans (mul_le_mul ih ha (norm_nonneg _) (by positivity))
    have hsecond :
        ‖b ^ n * (a - b)‖ ≤ Real.exp c ^ n * (‖a - b‖ * Real.exp c) := by
      have hstep : ‖a - b‖ ≤ ‖a - b‖ * Real.exp c :=
        le_mul_of_one_le_right (norm_nonneg _) he
      exact (norm_mul_le _ _).trans (mul_le_mul hpow hstep (norm_nonneg _) (by positivity))
    rw [hsplit]
    refine (norm_add_le _ _).trans ((add_le_add hfirst hsecond).trans ?_)
    rw [Nat.cast_succ, pow_succ]
    exact le_of_eq (by ring)

private theorem step_bound
    {R : Type u} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R]
    (a : ℕ → R) (d : R)
    (h : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) • (a n - 1)) atTop (𝓝 d)) :
    ∀ᶠ n : ℕ in atTop, ‖a n‖ ≤ Real.exp ((‖d‖ + 1) / ((n + 1 : ℕ) : ℝ)) := by
  have hlt : ‖d‖ < ‖d‖ + 1 := lt_add_one _
  filter_upwards [h.norm.eventually (gt_mem_nhds hlt)] with n hn
  change ‖((n + 1 : ℕ) : ℝ) • (a n - 1)‖ < ‖d‖ + 1 at hn
  rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hn
  have hd : ‖a n - 1‖ ≤ (‖d‖ + 1) / ((n + 1 : ℕ) : ℝ) := by
    apply (le_div_iff₀ (by positivity : 0 < ((n + 1 : ℕ) : ℝ))).2
    rw [mul_comm]
    exact hn.le
  calc
    ‖a n‖ = ‖a n - 1 + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖a n - 1‖ + ‖(1 : R)‖ := norm_add_le _ _
    _ ≤ (‖d‖ + 1) / ((n + 1 : ℕ) : ℝ) + 1 := add_le_add hd (le_of_eq norm_one)
    _ ≤ _ := Real.add_one_le_exp _

private theorem exponential_limit_in_algebra
    {R : Type u} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (f : ℝ → R) (D : R) (h₀ : f 0 = 1) (hf : HasDerivAt f D 0)
    (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ => f (t / ((n + 1 : ℕ) : ℝ)) ^ (n + 1))
      atTop (𝓝 (NormedSpace.exp (t • D))) := by
  let h := fun n : ℕ => t / ((n + 1 : ℕ) : ℝ)
  let e := fun s : ℝ => NormedSpace.exp (s • D)
  let C := ‖t • D‖ + 1
  have he₀ : e 0 = 1 := by simp only [e, zero_smul, NormedSpace.exp_zero]
  have he : HasDerivAt e D 0 := by
    simpa only [e, zero_smul, NormedSpace.exp_zero, mul_one] using
      (hasDerivAt_exp_smul_const' D (0 : ℝ))
  have h₁ : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) • (f (h n) - 1))
      atTop (𝓝 (t • D)) := by
    simpa only [h₀, h] using scaled_difference_limit f D hf t ht
  have h₂ : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) • (e (h n) - 1))
      atTop (𝓝 (t • D)) := by
    simpa only [he₀, h] using scaled_difference_limit e D he t ht
  have hdiff : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) • (f (h n) - e (h n)))
      atTop (𝓝 (0 : R)) := by
    simpa only [← smul_sub, sub_sub_sub_cancel_right, sub_self] using h₁.sub h₂
  have hlim : Tendsto
      (fun n : ℕ => ‖((n + 1 : ℕ) : ℝ) • (f (h n) - e (h n))‖ * Real.exp C)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero, zero_mul] using
      hdiff.norm.mul (tendsto_const_nhds (x := Real.exp C))
  have hpow (n : ℕ) : e (h n) ^ (n + 1) = NormedSpace.exp (t • D) := by
    let _ : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ R
    dsimp only [e, h]
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_div_cancel₀ _ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
  have hscalar (n : ℕ) :
      Real.exp (C / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) = Real.exp C := by
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => norm_nonneg _) ?_
  filter_upwards [step_bound (fun n => f (h n)) _ h₁,
    step_bound (fun n => e (h n)) _ h₂] with n hf' he'
  change ‖f (h n) ^ (n + 1) - NormedSpace.exp (t • D)‖ ≤
    ‖((n + 1 : ℕ) : ℝ) • (f (h n) - e (h n))‖ * Real.exp C
  rw [← hpow n, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), ← hscalar n]
  exact compare_powers _ _ (C / ((n + 1 : ℕ) : ℝ)) (by unfold C; positivity)
    hf' he' (n + 1)

private theorem affine_step_as_operator
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : ℝ → X →L[ℝ] X) (v : ℝ → X) (D : X →L[ℝ] X) (b : X)
    (hL₀ : L 0 = ContinuousLinearMap.id ℝ X) (hv₀ : v 0 = 0)
    (hL : HasDerivAt L D 0) (hv : HasDerivAt v b 0) :
    ∃ (T : ℝ → (X × ℝ) →L[ℝ] (X × ℝ)) (A : (X × ℝ) →L[ℝ] (X × ℝ)),
      T 0 = 1 ∧ HasDerivAt T A 0 ∧
      (∀ p, A p = (D p.1 + p.2 • b, 0)) ∧
      ∀ t p, T t p = (L t p.1 + p.2 • v t, p.2) := by
  let P := ContinuousLinearMap.fst ℝ X ℝ
  let Q := ContinuousLinearMap.snd ℝ X ℝ
  let i := ContinuousLinearMap.inl ℝ X ℝ
  let j := ContinuousLinearMap.inr ℝ X ℝ
  let K : X →L[ℝ] (X × ℝ) →L[ℝ] X :=
    ContinuousLinearMap.smulRightL ℝ (X × ℝ) X Q
  let U := fun t => (L t).comp P + K (v t)
  let B := D.comp P + K b
  let T := fun t => i.comp (U t) + j.comp Q
  let A := i.comp B
  have hLP : HasDerivAt (fun t => (L t).comp P) (D.comp P) 0 := by
    simpa only [ContinuousLinearMap.comp_zero, add_zero] using
      hL.clm_comp (hasDerivAt_const (0 : ℝ) P)
  have hKv : HasDerivAt (fun t => K (v t)) (K b) 0 := by
    simpa only [_root_.zero_apply, zero_add] using
      (hasDerivAt_const (0 : ℝ) K).clm_apply hv
  have hU : HasDerivAt U B 0 := hLP.add hKv
  have hi : HasDerivAt (fun t => i.comp (U t)) A 0 := by
    simpa only [A, ContinuousLinearMap.zero_comp, zero_add] using
      (hasDerivAt_const (0 : ℝ) i).clm_comp hU
  have hT : HasDerivAt T A 0 := by
    have hsum := hi.add (hasDerivAt_const (0 : ℝ) (j.comp Q))
    rw [add_zero] at hsum
    exact hsum
  have hB (p : X × ℝ) : A p = (D p.1 + p.2 • b, 0) := by
    rfl
  have hact (t : ℝ) (p : X × ℝ) :
      T t p = (L t p.1 + p.2 • v t, p.2) := by
    change (L t p.1 + p.2 • v t + 0, (0 : ℝ) + p.2) = _
    rw [add_zero, zero_add]
  have hzero : T 0 = 1 := by
    apply ContinuousLinearMap.ext
    intro p
    simp only [hact, hL₀, hv₀, smul_zero, add_zero, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.one_def]
  exact ⟨T, A, hzero, hT, hB, hact⟩

theorem powers_of_one_differentiable_affine_step_have_the_exact_exponential_limit :
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (L : ℝ → X →L[ℝ] X) (v : ℝ → X) (D : X →L[ℝ] X) (b : X),
    L 0 = ContinuousLinearMap.id ℝ X → v 0 = 0 →
    HasDerivAt L D 0 → HasDerivAt v b 0 →
    let G := fun (t : ℝ) (z : X) => L t z + v t;
    ∃ A : (X × ℝ) →L[ℝ] (X × ℝ),
      (∀ p, A p = (D p.1 + p.2 • b, 0)) ∧
      let F := fun (t : ℝ) (z : X) => (NormedSpace.exp (t • A) (z, 1)).1;
      F 0 = id ∧ (∀ z, HasDerivAt (fun t => F t z) (D z + b) 0) ∧
      ∀ t : ℝ, 0 < t → ∀ z : X,
        Tendsto (fun n : ℕ => (G (t / ((n + 1 : ℕ) : ℝ)))^[n + 1] z)
          atTop (𝓝 (F t z)) := by
  intro X _ _ _ L v D b hL₀ hv₀ hL hv G
  obtain ⟨T, A, hT₀, hT, hA, hact⟩ :=
    affine_step_as_operator L v D b hL₀ hv₀ hL hv
  refine ⟨A, hA, ?_⟩
  intro F
  let P := ContinuousLinearMap.fst ℝ X ℝ
  have hpow (s : ℝ) (z : X) (n : ℕ) :
      (T s ^ n) (z, 1) = ((G s)^[n] z, 1) := by
    induction n with
    | zero =>
      rw [pow_zero]
      rfl
    | succ n ih =>
      rw [pow_succ', iterate_succ_apply']
      change T s ((T s ^ n) (z, 1)) = _
      rw [ih, hact]
      change (L s ((G s)^[n] z) + (1 : ℝ) • v s, (1 : ℝ)) = _
      exact congrArg (fun w => (L s ((G s)^[n] z) + w, (1 : ℝ))) (one_smul ℝ (v s))
  have hF₀ : F 0 = id := by
    funext z
    dsimp only [F]
    rw [zero_smul, NormedSpace.exp_zero]
    rfl
  have hE : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A)) A 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, mul_one] using
      (hasDerivAt_exp_smul_const' A (0 : ℝ))
  have hEP : HasDerivAt (fun t : ℝ => P.comp (NormedSpace.exp (t • A)))
      (P.comp A) 0 := by
    simpa only [ContinuousLinearMap.zero_comp, zero_add] using
      (hasDerivAt_const (0 : ℝ) P).clm_comp hE
  have hF (z : X) : HasDerivAt (fun t => F t z) (D z + b) 0 := by
    have hval : HasDerivAt (fun t => F t z) ((P.comp A) (z, 1)) 0 := by
      simpa only [map_zero, add_zero] using!
        hEP.clm_apply (hasDerivAt_const (0 : ℝ) (z, (1 : ℝ)))
    have heq : (P.comp A) (z, 1) = D z + b := by
      change (A (z, 1)).1 = _
      rw [hA]
      exact congrArg (D z + ·) (one_smul ℝ b)
    rwa [heq] at hval
  refine ⟨hF₀, hF, ?_⟩
  intro t ht z
  let _ : Nontrivial (X × ℝ) :=
    ⟨⟨(0, 0), (0, 1), fun h => zero_ne_one (congrArg Prod.snd h)⟩⟩
  have hlim := exponential_limit_in_algebra T A hT₀ hT t ht
  let eval : ((X × ℝ) →L[ℝ] (X × ℝ)) →L[ℝ] X :=
    P.comp (ContinuousLinearMap.apply ℝ (X × ℝ) (z, (1 : ℝ)))
  have hev := (eval.continuous.tendsto (NormedSpace.exp (t • A))).comp hlim
  refine hev.congr' (Eventually.of_forall ?_)
  intro n
  change ((T (t / ((n + 1 : ℕ) : ℝ)) ^ (n + 1)) (z, 1)).1 = _
  exact congrArg Prod.fst (hpow _ _ _)

private theorem checkedExpected :
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (L : ℝ → X →L[ℝ] X) (v : ℝ → X) (D : X →L[ℝ] X) (b : X),
    L 0 = ContinuousLinearMap.id ℝ X → v 0 = 0 →
    HasDerivAt L D 0 → HasDerivAt v b 0 →
    let G := fun (t : ℝ) (z : X) => L t z + v t;
    ∃ A : (X × ℝ) →L[ℝ] (X × ℝ),
      (∀ p, A p = (D p.1 + p.2 • b, 0)) ∧
      let F := fun (t : ℝ) (z : X) => (NormedSpace.exp (t • A) (z, 1)).1;
      F 0 = id ∧ (∀ z, HasDerivAt (fun t => F t z) (D z + b) 0) ∧
      ∀ t : ℝ, 0 < t → ∀ z : X,
        Tendsto (fun n : ℕ => (G (t / ((n + 1 : ℕ) : ℝ)))^[n + 1] z)
          atTop (𝓝 (F t z)) := powers_of_one_differentiable_affine_step_have_the_exact_exponential_limit.{u}

end KnotHolonomy.ProofExecution20261113.OriginalPowersOfOneDifferentiableAffineStepHaveTheExactExponentialLimit
