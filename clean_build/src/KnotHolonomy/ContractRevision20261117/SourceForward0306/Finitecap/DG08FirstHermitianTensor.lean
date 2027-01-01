import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentScalarExtension

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients

private def castQComplex : ℚ →ₗ[ℚ] ℂ :=
  Algebra.linearMap ℚ ℂ

def conjugateOverQ : ℂ →ₗ[ℚ] ℂ where
  toFun z := star z
  map_add' := star_add
  map_smul' q z := by
    simp [Algebra.smul_def]

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- Conjugate the complex factor only. The real/rational chain datum is
left fixed; the semilinear map has the actual complex conjugation scalar. -/
def tensorFirstConjugation : (ℂ ⊗[ℚ] V) →ₛₗ[starRingEnd ℂ] (ℂ ⊗[ℚ] V) where
  toFun := TensorProduct.map conjugateOverQ (LinearMap.id : V →ₗ[ℚ] V)
  map_add' := map_add _
  map_smul' c z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a v =>
      change (TensorProduct.map conjugateOverQ LinearMap.id) ((c*a) ⊗ₜ[ℚ] v) =
        star c • (TensorProduct.map conjugateOverQ LinearMap.id) (a ⊗ₜ[ℚ] v)
      rw [TensorProduct.map_tmul,TensorProduct.map_tmul]
      change (star (c*a)) ⊗ₜ[ℚ] v = ((star c)*(star a)) ⊗ₜ[ℚ] v
      rw [star_mul,mul_comm]
    | add a b ha hb => simp only [smul_add,map_add,ha,hb]

@[simp] theorem tensorFirstConjugation_tmul (c : ℂ) (v : V) :
    tensorFirstConjugation (c ⊗ₜ[ℚ] v) = star c ⊗ₜ[ℚ] v := rfl

private def tensorSecond (B : V →ₗ[ℚ] W →ₗ[ℚ] ℚ) :
    V →ₗ[ℚ] ((ℂ ⊗[ℚ] W) →ₗ[ℂ] ℂ) where
  toFun v := LinearMap.liftBaseChange ℂ (castQComplex.comp (B v))
  map_add' v w := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro c y
    simp [LinearMap.liftBaseChange_tmul,mul_add]
  map_smul' q v := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro c y
    simp [LinearMap.liftBaseChange_tmul,castQComplex,Algebra.smul_def,Rat.cast_mul,mul_left_comm]

def tensorBilinear (B : V →ₗ[ℚ] W →ₗ[ℚ] ℚ) :
    (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] W) →ₗ[ℂ] ℂ :=
  LinearMap.liftBaseChange ℂ (tensorSecond B)

/-- First-slot Hermitian scalar convention: linear in the second slot
and conjugate-linear in the first, over the literal scalar extension. -/
def firstHermitianTensor (B : V →ₗ[ℚ] W →ₗ[ℚ] ℚ) :
    (ℂ ⊗[ℚ] V) →ₛₗ[starRingEnd ℂ] (ℂ ⊗[ℚ] W) →ₗ[ℂ] ℂ :=
  (tensorBilinear B).comp tensorFirstConjugation

theorem firstHermitianTensor_tmul (B : V →ₗ[ℚ] W →ₗ[ℚ] ℚ)
    (a b : ℂ) (v : V) (w : W) :
    firstHermitianTensor B (a ⊗ₜ[ℚ] v) (b ⊗ₜ[ℚ] w) =
      star a * b * (B v w : ℂ) := by
  change tensorBilinear B (tensorFirstConjugation (a ⊗ₜ[ℚ] v)) (b ⊗ₜ[ℚ] w) = _
  rw [tensorFirstConjugation_tmul]
  unfold tensorBilinear
  rw [LinearMap.liftBaseChange_tmul]
  change star a • (LinearMap.liftBaseChange ℂ (castQComplex.comp (B v)) (b ⊗ₜ[ℚ] w)) = _
  rw [LinearMap.liftBaseChange_tmul]
  change star a * (b * (B v w:ℂ)) = _
  rw [mul_assoc]

#print axioms firstHermitianTensor_tmul
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
