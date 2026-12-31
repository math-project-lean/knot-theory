import KnotHolonomy.ProofExecution20261113.OriginalPowersOfOneDifferentiableAffineStepHaveTheExactExponentialLimit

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
open KnotHolonomy.ProofExecution20261113.OriginalPowersOfOneDifferentiableAffineStepHaveTheExactExponentialLimit

namespace KnotHolonomy.ProofExecution20261113.OriginalClosedSimultaneousArrowsAloneForceTheOrbitVelocityToBeInjective

universe u

private theorem generator_kernel_fixed
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (B : Y →L[ℝ] Y) (p : Y) (hp : B p = 0) :
    NormedSpace.exp B p = p := by
  let E : (Y →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y p
  let term := fun n : ℕ => E (((Nat.factorial n : ℝ)⁻¹) • B ^ n)
  have hsum : HasSum term (NormedSpace.exp B p) :=
    E.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B)
  have hvanish (n : ℕ) (hn : n ≠ 0) : term n = 0 := by
    cases n with
    | zero => exact (hn rfl).elim
    | succ m =>
      have hpow : (B ^ (m + 1)) p = 0 := by
        rw [pow_succ]
        change (B ^ m) (B p) = 0
        rw [hp, map_zero]
      change (Nat.factorial (m + 1) : ℝ)⁻¹ • (B ^ (m + 1)) p = 0
      rw [hpow, smul_zero]
  have hzero : term 0 = p := by
    simp only [term, E, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  exact (hsum.unique (hasSum_single 0 hvanish)).trans hzero

theorem closed_simultaneous_arrows_alone_force_the_orbit_velocity_to_be_injective :
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (L : ℝ → X →L[ℝ] X) (v : ℝ → X) (D : X →L[ℝ] X) (b : X),
    L 0 = ContinuousLinearMap.id ℝ X → v 0 = 0 →
    HasDerivAt L D 0 → HasDerivAt v b 0 →
    let G := fun (t : ℝ) (z : X) => L t z + v t;
    ∀ (x : X) (A : (X → X) → Prop),
    (∀ f g : X → X, A f → A g → A (f ∘ g)) →
    (∀ t, A (G t)) → IsClosed {f : X → X | A f} →
    (∀ f, A f → f x = x → f 0 = 0) →
    HasDerivAt (fun t => G t x) 0 0 → b = 0 := by
  intro X _ _ _ L v D b hL₀ hv₀ hL hv G x A hcomp hG hclosed hstab hx
  obtain ⟨B, hB, hflow⟩ :=
    powers_of_one_differentiable_affine_step_have_the_exact_exponential_limit
      X L v D b hL₀ hv₀ hL hv
  let F := fun (t : ℝ) (z : X) => (NormedSpace.exp (t • B) (z, 1)).1
  obtain ⟨hF₀, hder, hlim⟩ := hflow
  have hiter (s : ℝ) (n : ℕ) : A ((G s)^[n + 1]) := by
    induction n with
    | zero => simpa only [Nat.zero_add, iterate_one] using hG s
    | succ n ih =>
      rw [iterate_succ']
      exact hcomp _ _ (hG s) ih
  have hF (t : ℝ) (ht : 0 < t) : A (F t) := by
    let seq := fun n : ℕ => (G (t / ((n + 1 : ℕ) : ℝ)))^[n + 1]
    have hseq : Tendsto seq atTop (𝓝 (F t)) := tendsto_pi_nhds.mpr (hlim t ht)
    have hmem : ∀ᶠ n in atTop, seq n ∈ {f : X → X | A f} :=
      Eventually.of_forall fun n => hiter (t / ((n + 1 : ℕ) : ℝ)) n
    exact hclosed.mem_of_tendsto hseq hmem
  have hdx : HasDerivAt (fun t => G t x) (D x + b) 0 := by
    simpa only [map_zero, add_zero] using!
      (hL.clm_apply (hasDerivAt_const (0 : ℝ) x)).add hv
  have hz : D x + b = 0 := hdx.unique hx
  have hker : B (x, 1) = 0 := by
    rw [hB]
    change (D x + (1 : ℝ) • b, (0 : ℝ)) = (0, 0)
    rw [one_smul, hz]
  have hfix (t : ℝ) : F t x = x := by
    have hker' : (t • B) (x, 1) = 0 := by
      change t • B (x, 1) = 0
      rw [hker, smul_zero]
    exact congrArg Prod.fst (generator_kernel_fixed (t • B) (x, 1) hker')
  have hbase (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) : F t 0 = 0 := by
    rcases (show 0 ≤ t from ht).eq_or_lt with h | h
    · subst t
      exact congrFun hF₀ 0
    exact hstab _ (hF t h) (hfix t)
  have hd : HasDerivAt (fun t => F t 0) b 0 := by
    simpa only [map_zero, zero_add] using! hder 0
  have hd₀ : HasDerivWithinAt (fun t => F t 0) 0 (Set.Ici (0 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : X)).hasDerivWithinAt.congr hbase
      (hbase 0 Set.self_mem_Ici)
  exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Ici 0 0 Set.self_mem_Ici)
    hd.hasDerivWithinAt hd₀

private theorem checkedExpected :
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (L : ℝ → X →L[ℝ] X) (v : ℝ → X) (D : X →L[ℝ] X) (b : X),
    L 0 = ContinuousLinearMap.id ℝ X → v 0 = 0 →
    HasDerivAt L D 0 → HasDerivAt v b 0 →
    let G := fun (t : ℝ) (z : X) => L t z + v t;
    ∀ (x : X) (A : (X → X) → Prop),
    (∀ f g : X → X, A f → A g → A (f ∘ g)) →
    (∀ t, A (G t)) → IsClosed {f : X → X | A f} →
    (∀ f, A f → f x = x → f 0 = 0) →
    HasDerivAt (fun t => G t x) 0 0 → b = 0 := closed_simultaneous_arrows_alone_force_the_orbit_velocity_to_be_injective.{u}

end KnotHolonomy.ProofExecution20261113.OriginalClosedSimultaneousArrowsAloneForceTheOrbitVelocityToBeInjective
