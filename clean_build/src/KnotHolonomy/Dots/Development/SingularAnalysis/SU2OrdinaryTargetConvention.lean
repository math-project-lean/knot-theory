import KnotHolonomy.Dots.Development.SingularAnalysis.SU2CoulombNormalization
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2SingularModel

/-! Exact bounded target convention from the existing normalized d* + sqrt(2)d+
rows to ordinary -d* + d+. This never substitutes a weighted adjoint. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped SchwartzMap

namespace KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
open SU2HilbertTrace

/-- Change only the ordinary Coulomb row's sign. -/
def coulombSign : RealForm →L[ℝ] RealForm := LinearMap.toContinuousLinearMap {
  toFun a := WithLp.toLp 2 ![-a 0, a 1, a 2, a 3]
  map_add' a b := by ext i; fin_cases i <;> simp; abel
  map_smul' c a := by ext i; fin_cases i <;> simp }

theorem coulombSign_apply (a : RealForm) :
    coulombSign a = WithLp.toLp 2 ![-a 0, a 1, a 2, a 3] := rfl

theorem coulombSign_involutive (a : RealForm) : coulombSign (coulombSign a) = a := by
  ext i; fin_cases i <;> simp [coulombSign]

theorem coulombSign_norm (a : RealForm) : ‖coulombSign a‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, coulombSign]

def coulombSignEquiv : RealForm ≃L[ℝ] RealForm :=
  ContinuousLinearEquiv.equivOfInverse coulombSign coulombSign
    coulombSign_involutive coulombSign_involutive

/-- Actual constant target equivalence to the revised manuscript's ordinary convention. -/
def ordinaryTarget : RealForm ≃L[ℝ] RealForm := normalizationEquiv.symm.trans coulombSignEquiv

theorem ordinaryTarget_apply (a : RealForm) :
    ordinaryTarget a = WithLp.toLp 2
      ![-a 0, (Real.sqrt 2)⁻¹ • a 1, (Real.sqrt 2)⁻¹ • a 2, (Real.sqrt 2)⁻¹ • a 3] := rfl

theorem ordinaryTarget_norm_le (a : RealForm) : ‖ordinaryTarget a‖ ≤ ‖a‖ := by
  change ‖coulombSign (denormalize a)‖ ≤ _
  rw [coulombSign_norm]
  exact denormalize_norm_le a

theorem ordinaryTarget_reverse_bound (a : RealForm) :
    ‖a‖ ≤ Real.sqrt 2 * ‖ordinaryTarget a‖ := by
  have h := normalize_norm_le (denormalize a)
  rw [normalize_denormalize] at h
  change ‖a‖ ≤ Real.sqrt 2 * ‖coulombSign (denormalize a)‖
  rw [coulombSign_norm]
  exact h

/-- Explicit native original-reference rows under the ordinary-adjoint target convention. -/
theorem ordinaryTarget_principalCore_native (omega : ℝ) (a : 𝓢(Base, RealForm)) (p : Base) :
    (fun j => toMatrix (ordinaryTarget (SU2SingularModel.principalCore omega a p) j)) =
      ![-SU2SingularModel.nativeRows omega a p 0,
        (Real.sqrt 2)⁻¹ • SU2SingularModel.nativeRows omega a p 1,
        (Real.sqrt 2)⁻¹ • SU2SingularModel.nativeRows omega a p 2,
        (Real.sqrt 2)⁻¹ • SU2SingularModel.nativeRows omega a p 3] := by
  have h := SU2SingularModel.principalCore_native omega a p
  funext j
  fin_cases j <;> simp [ordinaryTarget_apply, ← h, -toMatrix_apply]

end KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
