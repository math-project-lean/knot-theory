import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01IntegralRationalPairNaturality
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
variable {V : Type*} [AddCommGroup V] [Module ℚ V] {P : Type*} [AddCommGroup P] [Module ℤ P]
variable (f : P →+ V) (den : ∀ y,∃ m : ℕ,0<m ∧ ∃ x,m • y = f x)
include den in
theorem qzero_of_positive_multiples [Subsingleton P] : Subsingleton V := by
  have h (y : V) : y = 0 := by
    obtain ⟨m,hm,x,hx⟩ := den y
    rw [Subsingleton.elim x 0,map_zero] at hx
    have q : (m:ℚ) • y = 0 := by rwa [Nat.cast_smul_eq_nsmul]
    exact (smul_eq_zero.mp q).resolve_left (by exact_mod_cast hm.ne')
  exact ⟨fun x y => (h x).trans (h y).symm⟩
include den in
def actual_rational_line (ker : ∀ x,f x = 0 → ∃ m : ℕ,0<m ∧ m • x = 0) (e : P ≃ₗ[ℤ] ℤ) :
    V ≃ₗ[ℚ] ℚ := by
  let z := e.symm 1
  let v := f z
  have nz : v ≠ 0 := by
    intro h
    obtain ⟨m,hm,h₀⟩ := ker _ h
    have eq := congrArg e h₀
    simp only [map_nsmul,map_zero,z,LinearEquiv.apply_symm_apply,nsmul_eq_mul,mul_one] at eq
    exact hm.ne' (by exact_mod_cast eq)
  let L : ℚ →ₗ[ℚ] V := LinearMap.toSpanSingleton ℚ V v
  refine (LinearEquiv.ofBijective L ⟨?_,?_⟩).symm
  · intro a b h
    have hh : (a-b) • v = 0 := by rw [sub_smul,sub_eq_zero]; exact h
    exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right nz)
  · intro y
    obtain ⟨m,hm,x,hx⟩ := den y
    have xp : x = (e x) • z := by apply e.injective; simp [z]
    have w : (m:ℚ) • y = ((e x : ℤ) : ℚ) • v := by
      rw [Nat.cast_smul_eq_nsmul,hx]
      calc
        f x = f (e x • z) := congrArg f xp
        _ = _ := by rw [map_zsmul,Int.cast_smul_eq_zsmul]
    refine ⟨(m:ℚ)⁻¹*(e x : ℤ),?_⟩
    change ((m:ℚ)⁻¹*(e x : ℤ)) • v = y
    rw [mul_smul,←w,←mul_smul,inv_mul_cancel₀ (by exact_mod_cast hm.ne'),one_smul]
#print axioms actual_rational_line
#print axioms qzero_of_positive_multiples
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
