import P040DG11CubeCoefficient

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductCube
open DG01 DG01.RationalCap PD04 P040DG05 P040DG11

theorem rationalize_calibrated_generator {P : Type*} [AddCommGroup P] [Module ℤ P]
    {W : Type*} [AddCommGroup W] [Module ℚ W] (f : P →+ W)
    (den : ∀ y, ∃ m : ℕ, 0 < m ∧ ∃ x, m • y = f x)
    (ker : ∀ x, f x = 0 → ∃ m : ℕ, 0 < m ∧ m • x = 0)
    (z : P) (e : P ≃ₗ[ℤ] ℤ) (he : e z = 1) :
    ∃ E : W ≃ₗ[ℚ] ℚ, E (f z) = 1 ∧ ∀ w, w = E w • f z := by
  have nz : f z ≠ 0 := by
    intro hz
    obtain ⟨m,hm,h⟩ := ker z hz
    have h' := congrArg e h
    simp only [map_nsmul,map_zero,he,nsmul_eq_mul,mul_one] at h'
    exact hm.ne' (by exact_mod_cast h')
  let L : ℚ →ₗ[ℚ] W := LinearMap.toSpanSingleton ℚ W (f z)
  have injective : Function.Injective L := by
    intro a b h
    have hh : (a-b) • f z = 0 := by rw [sub_smul,sub_eq_zero]; exact h
    exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right nz)
  have surjective : Function.Surjective L := by
    intro y
    obtain ⟨m,hm,x,hx⟩ := den y
    have xp : x = e x • z := by apply e.injective; simp [he]
    have w : (m:ℚ) • y = (e x:ℚ) • f z := by
      rw [Nat.cast_smul_eq_nsmul,hx]
      calc
        f x = f (e x • z) := congrArg f xp
        _ = _ := by rw [map_zsmul,Int.cast_smul_eq_zsmul]
    refine ⟨(m:ℚ)⁻¹ * e x,?_⟩
    change ((m:ℚ)⁻¹ * e x) • f z = y
    rw [mul_smul,←w,←mul_smul,inv_mul_cancel₀ (by exact_mod_cast hm.ne'),one_smul]
  let E := LinearEquiv.ofBijective L ⟨injective,surjective⟩
  refine ⟨E.symm,?_,?_⟩
  · have h : E 1 = f z := one_smul ℚ (f z)
    rw [←h,E.symm_apply_apply]
  · intro w
    exact (E.apply_symm_apply w).symm

def rationalLiteralEightClass : (punctureQ 8).homology 8 :=
  (integerToRationalRelativeH ({(0:V 8)}ᶜ) 8).hom literalEightClass

theorem rational_literal_eight_calibration :
    ∃ E : (punctureQ 8).homology 8 ≃ₗ[ℚ] ℚ,
      E rationalLiteralEightClass = 1 ∧ ∀ w, w = E w • rationalLiteralEightClass := by
  obtain ⟨e,he,_⟩ := eight_true_local_calibration
  have h := actual_relative_integer_to_rational ({(0:V 8)}ᶜ) 8
  exact rationalize_calibrated_generator (W := (punctureQ 8).homology 8)
    (integerToRationalRelativeH ({(0:V 8)}ᶜ) 8).hom.toAddMonoidHom h.1 h.2 literalEightClass e he

def rationalLiteralFourClass : (punctureQ 4).homology 4 :=
  (integerToRationalRelativeH ({(0:V 4)}ᶜ) 4).hom literalFourClass

theorem rational_literal_four_calibration :
    ∃ E : (punctureQ 4).homology 4 ≃ₗ[ℚ] ℚ,
      E rationalLiteralFourClass = 1 ∧ ∀ w, w = E w • rationalLiteralFourClass := by
  obtain ⟨e,he,_⟩ := four_true_local_calibration
  have h := actual_relative_integer_to_rational ({(0:V 4)}ᶜ) 4
  exact rationalize_calibrated_generator (W := (punctureQ 4).homology 4)
    (integerToRationalRelativeH ({(0:V 4)}ᶜ) 4).hom.toAddMonoidHom h.1 h.2 literalFourClass e he

/-- A genuine scalar evaluation equal to one on both a candidate and the
fixed positive literal class identifies them in the actual rational group. -/
theorem rational_eight_evaluation_unique (F : (punctureQ 8).homology 8 →ₗ[ℚ] ℚ)
    (positive : F rationalLiteralEightClass = 1)
    (w : (punctureQ 8).homology 8) (value : F w = 1) : w = rationalLiteralEightClass := by
  obtain ⟨E,_,span⟩ := rational_literal_eight_calibration
  have h : E w = 1 := by
    have hv := congrArg F (span w)
    simpa only [value,map_smul,positive,smul_eq_mul,mul_one] using hv.symm
  rw [span w,h,one_smul]

#print axioms rational_literal_eight_calibration
#print axioms rational_literal_four_calibration
#print axioms rational_eight_evaluation_unique
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductCube
