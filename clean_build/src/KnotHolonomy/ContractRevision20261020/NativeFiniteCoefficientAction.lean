import KnotHolonomy.ContractRevision20261020.NativeHodgeArbitraryBasis

/-! Finite coefficient matrices act on actual real modules, including
tempered distributions. The exterior-square matrix is exactly the
original oriented-minor pullback, and no topology on distributions is
replaced by a normed surrogate. -/
noncomputable section
set_option autoImplicit false
open Function
open scoped BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.FullContracts20261013

variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
variable {W Z : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]

def nativeCoefficientMatrixAction (A : Matrix ι κ ℝ) (u : κ → W) (i : ι) : W :=
  ∑ j, A i j • u j

theorem nativeCoefficientMatrixAction_mul (A : Matrix ι κ ℝ) (B : Matrix κ η ℝ) (u : η → W) :
    nativeCoefficientMatrixAction (A*B) u =
      nativeCoefficientMatrixAction A (nativeCoefficientMatrixAction B u) := by
  funext i
  simp only [nativeCoefficientMatrixAction,Matrix.mul_apply,Finset.sum_smul,
    Finset.smul_sum,mul_smul]
  exact Finset.sum_comm

theorem nativeCoefficientMatrixAction_one [DecidableEq ι] (u : ι → W) :
    nativeCoefficientMatrixAction (1 : Matrix ι ι ℝ) u = u := by
  funext i
  simp [nativeCoefficientMatrixAction,Matrix.one_apply]

theorem nativeCoefficientMatrixAction_zero (u : κ → W) :
    nativeCoefficientMatrixAction (0 : Matrix ι κ ℝ) u = 0 := by
  funext i
  simp [nativeCoefficientMatrixAction]

theorem nativeCoefficientMatrixAction_add (A B : Matrix ι κ ℝ) (u : κ → W) :
    nativeCoefficientMatrixAction (A+B) u =
      nativeCoefficientMatrixAction A u + nativeCoefficientMatrixAction B u := by
  funext i
  simp only [nativeCoefficientMatrixAction,Matrix.add_apply,add_smul,
    Finset.sum_add_distrib,Pi.add_apply]

theorem nativeCoefficientMatrixAction_sub (A B : Matrix ι κ ℝ) (u : κ → W) :
    nativeCoefficientMatrixAction (A-B) u =
      nativeCoefficientMatrixAction A u - nativeCoefficientMatrixAction B u := by
  funext i
  simp only [nativeCoefficientMatrixAction,Matrix.sub_apply,sub_smul,
    Finset.sum_sub_distrib,Pi.sub_apply]

theorem nativeCoefficientMatrixAction_map_add (A : Matrix ι κ ℝ) (u v : κ → W) :
    nativeCoefficientMatrixAction A (u+v) =
      nativeCoefficientMatrixAction A u + nativeCoefficientMatrixAction A v := by
  funext i
  simp only [nativeCoefficientMatrixAction,Pi.add_apply,smul_add,Finset.sum_add_distrib]

theorem nativeCoefficientMatrixAction_map_sub (A : Matrix ι κ ℝ) (u v : κ → W) :
    nativeCoefficientMatrixAction A (u-v) =
      nativeCoefficientMatrixAction A u - nativeCoefficientMatrixAction A v := by
  funext i
  simp only [nativeCoefficientMatrixAction,Pi.sub_apply,smul_sub,Finset.sum_sub_distrib]

theorem nativeCoefficientMatrixAction_smul (A : Matrix ι κ ℝ) (r : ℝ) (u : κ → W) :
    nativeCoefficientMatrixAction (r • A) u = r • nativeCoefficientMatrixAction A u := by
  funext i
  simp only [nativeCoefficientMatrixAction,Matrix.smul_apply,smul_eq_mul,
    Pi.smul_apply,Finset.smul_sum,mul_smul]

theorem nativeCoefficientMatrixAction_linear_map (A : Matrix ι κ ℝ) (u : κ → W) (L : W →ₗ[ℝ] Z) :
    (fun i => L (nativeCoefficientMatrixAction A u i)) =
      nativeCoefficientMatrixAction A (fun j => L (u j)) := by
  funext i
  simp only [nativeCoefficientMatrixAction,map_sum,map_smul]

theorem nativeCoefficientMatrixAction_injective [DecidableEq ι]
    (A : Matrix κ ι ℝ) (B : Matrix ι κ ℝ) (hBA : B*A = 1) :
    Injective (nativeCoefficientMatrixAction (W := W) A) := by
  intro u v h
  have h' := congrArg (nativeCoefficientMatrixAction B) h
  simpa only [← nativeCoefficientMatrixAction_mul,hBA,nativeCoefficientMatrixAction_one] using h'

theorem nativeCoefficientMatrixAction_ext [DecidableEq κ]
    (A B : Matrix ι κ ℝ)
    (h : ∀ u : κ → ℝ, nativeCoefficientMatrixAction A u = nativeCoefficientMatrixAction B u) :
    A = B := by
  ext i j
  have h' := congrFun (h (Pi.single j 1)) i
  simpa [nativeCoefficientMatrixAction,Pi.single_apply] using h'

/-- The literal six-by-six oriented-minor matrix, in the original pair
order 01,02,03,23,31,12. -/
def nativeExteriorTwoMatrix (R : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun k l => R (ASDGeometry.pairFirst l) (ASDGeometry.pairFirst k) *
      R (ASDGeometry.pairSecond l) (ASDGeometry.pairSecond k) -
    R (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond k) *
      R (ASDGeometry.pairSecond l) (ASDGeometry.pairFirst k)

theorem nativeExteriorTwoMatrix_action {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (R : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 6 → U) :
    nativeCoefficientMatrixAction (nativeExteriorTwoMatrix R) u =
      actualTwoFormCoefficientPullback R u := rfl

theorem nativeExteriorTwoMatrix_mul (R S : Matrix (Fin 4) (Fin 4) ℝ) :
    nativeExteriorTwoMatrix (R*S) = nativeExteriorTwoMatrix S * nativeExteriorTwoMatrix R := by
  apply nativeCoefficientMatrixAction_ext
  intro u
  rw [nativeCoefficientMatrixAction_mul]
  exact (actualTwoFormCoefficientPullback_comp R S u).symm

theorem nativeExteriorTwoMatrix_one :
    nativeExteriorTwoMatrix (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
  apply nativeCoefficientMatrixAction_ext
  intro u
  rw [nativeCoefficientMatrixAction_one]
  exact nativeTwoFormCoefficientPullback_one u

theorem nativeExteriorTwoMatrix_inverse (R S : Matrix (Fin 4) (Fin 4) ℝ) (hRS : R*S = 1) :
    nativeExteriorTwoMatrix S * nativeExteriorTwoMatrix R = 1 := by
  rw [← nativeExteriorTwoMatrix_mul,hRS,nativeExteriorTwoMatrix_one]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
