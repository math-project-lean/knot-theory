import CorePiece

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

open scoped BigOperators

namespace Knot036.Membrane

universe u v w

variable {A : Type u} {B : Type v} {V : Type w}
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup V] [Module ℂ V]

private theorem liftSectorPowSucc (T : A →ₗ[ℂ] A) (j : ℕ) (a : A) :
    (T ^ (j + 1)) a = T ((T ^ j) a) := by
  rw [pow_succ' T j] <;> rfl

private theorem liftSectorSumRotate {X : Type*} [AddCommGroup X]
    (term : ℕ → X) (n : ℕ) (hcycle : term n = term 0) :
    (∑ j ∈ Finset.range n, term (j + 1)) = ∑ j ∈ Finset.range n, term j := by
  have hshift : (∑ j ∈ Finset.range n, term j) + term n =
      (∑ j ∈ Finset.range n, term (j + 1)) + term 0 :=
    (Finset.sum_range_succ term n).symm.trans (Finset.sum_range_succ' term n)
  rw [hcycle] at hshift
  exact (add_right_cancel hshift).symm

private theorem liftSectorVector
    (q : A →ₗ[ℂ] B) (T : A →ₗ[ℂ] A) (R : B →ₗ[ℂ] B)
    (n : ℕ) (hn : 0 < n) (z : ℂ) (hz : z ^ n = 1)
    (ht : ∀ a, (T ^ n) a = a) (hc : ∀ a, q (T a) = R (q a))
    (a : A) (y : B) (ha : q a = y) (hy : R y = z • y) :
    ∃ b : A, q b = y ∧ T b = z • b := by
  have hz0 : z ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow (Nat.ne_of_gt hn)] at hz
    exact zero_ne_one hz
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  let term (j : ℕ) : A := z⁻¹ ^ j • (T ^ j) a
  let average : A := (n : ℂ)⁻¹ • (∑ j ∈ Finset.range n, term j)
  have hpower (j : ℕ) : q ((T ^ j) a) = z ^ j • y := by
    induction j with
    | zero =>
        rw [pow_zero, pow_zero, one_smul]
        exact ha
    | succ j ih =>
        rw [liftSectorPowSucc T j a, hc, ih, map_smul, hy, smul_smul, pow_succ z j]
  have hterm (j : ℕ) : q (term j) = y := by
    change q (z⁻¹ ^ j • (T ^ j) a) = y
    rw [map_smul, hpower, inv_pow, smul_smul, inv_mul_cancel₀ (pow_ne_zero j hz0), one_smul]
  have hread : q average = y := by
    simp only [average, map_smul, map_sum, hterm, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℂ n, smul_smul, inv_mul_cancel₀ hn0, one_smul]
  have hcycle : term n = term 0 := by
    simp only [term, inv_pow, hz, inv_one, ht, pow_zero, one_smul] <;> rfl
  have hstep (j : ℕ) : T (term j) = z • term (j + 1) := by
    change T (z⁻¹ ^ j • (T ^ j) a) =
      z • (z⁻¹ ^ (j + 1) • (T ^ (j + 1)) a)
    rw [map_smul, liftSectorPowSucc T j a, pow_succ' (z⁻¹) j, smul_smul,
      ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
  have hsum : T (∑ j ∈ Finset.range n, term j) = z • (∑ j ∈ Finset.range n, term j) := by
    calc
      _ = ∑ j ∈ Finset.range n, z • term (j + 1) := by simp only [map_sum, hstep]
      _ = _ := by rw [← Finset.smul_sum, liftSectorSumRotate term n hcycle]
  refine ⟨average, hread, ?_⟩
  simpa only [average, map_smul, hsum, smul_smul, mul_comm]

/-- A linear map with image in the z-eigenspace lifts linearly to the z-eigenspace. -/
theorem lift_sector
    (q : A →ₗ[ℂ] B) (hq : Function.Surjective q)
    (T : A →ₗ[ℂ] A) (R : B →ₗ[ℂ] B)
    (n : ℕ) (hn : 0 < n) (z : ℂ) (hz : z ^ n = 1)
    (ht : ∀ a, (T ^ n) a = a) (hc : ∀ a, q (T a) = R (q a))
    (f : V →ₗ[ℂ] B) (hf : ∀ v, R (f v) = z • f v) :
    ∃ g : V →ₗ[ℂ] A, (∀ v, q (g v) = f v) ∧ (∀ v, T (g v) = z • g v) := by
  classical
  let basis := Module.Basis.ofVectorSpace ℂ V
  have hlift (i : Module.Basis.ofVectorSpaceIndex ℂ V) :
      ∃ b : A, q b = f (basis i) ∧ T b = z • b := by
    obtain ⟨a, ha⟩ := hq (f (basis i))
    exact liftSectorVector q T R n hn z hz ht hc a (f (basis i)) ha (hf (basis i))
  choose point hpoint_q hpoint_T using hlift
  let g : V →ₗ[ℂ] A := basis.constr ℂ point
  have hqg : q.comp g = f := by
    apply basis.ext
    intro i
    simpa only [LinearMap.comp_apply, g, Module.Basis.constr_basis] using hpoint_q i
  have hTg : T.comp g = z • g := by
    apply basis.ext
    intro i
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, g, Module.Basis.constr_basis]
      using hpoint_T i
  exact ⟨g, fun x => DFunLike.congr_fun hqg x, fun x => DFunLike.congr_fun hTg x⟩

/-- The unweighted cyclic sum vanishes exactly when the fixed space is trivial. -/
theorem cyclic_sum_eq_zero_iff_fixed_eq_zero
    (T : A →ₗ[ℂ] A) (n : ℕ) (hn : 0 < n) (ht : ∀ a, (T ^ n) a = a) :
    (∀ a, (∑ j ∈ Finset.range n, (T ^ j) a) = 0) ↔
      ∀ b, T b = b → b = 0 := by
  constructor
  · intro hsum b hb
    have hpower (j : ℕ) : (T ^ j) b = b := by
      induction j with
      | zero => rw [pow_zero] <;> rfl
      | succ j ih => rw [liftSectorPowSucc T j b, ih, hb]
    have hzero : (n : ℂ) • b = 0 := by
      simpa only [hpower, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℂ n] using hsum b
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    simpa only [smul_smul, inv_mul_cancel₀ hn0, one_smul, smul_zero] using
      congrArg (fun x : A => (n : ℂ)⁻¹ • x) hzero
  · intro hfixed a
    let term (j : ℕ) : A := (T ^ j) a
    have hcycle : term n = term 0 := by
      change (T ^ n) a = (T ^ 0) a
      rw [ht, pow_zero] <;> rfl
    have hstep (j : ℕ) : T (term j) = term (j + 1) :=
      (liftSectorPowSucc T j a).symm
    apply hfixed
    change T (∑ j ∈ Finset.range n, term j) = ∑ j ∈ Finset.range n, term j
    simpa only [map_sum, hstep] using liftSectorSumRotate term n hcycle

#print axioms lift_sector
#print axioms cyclic_sum_eq_zero_iff_fixed_eq_zero

end Knot036.Membrane
end
