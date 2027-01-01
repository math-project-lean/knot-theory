import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20LiteralCapPairs
import Mathlib.LinearAlgebra.TensorProduct.Tower
noncomputable section
set_option autoImplicit false
open CategoryTheory
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20Actual
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts

def complexifyCochain {V : Type} [AddCommGroup V] [Module ℚ V] :
    (V →ₗ[ℚ] ℂ) ≃ (ℂ ⊗[ℚ] V →ₗ[ℂ] ℂ) where
  toFun := LinearMap.liftBaseChange ℂ
  invFun t := (t.restrictScalars ℚ).comp (TensorProduct.mk ℚ ℂ V 1)
  left_inv f := by
    ext v
    change (f.liftBaseChange ℂ) ((1:ℂ) ⊗ₜ[ℚ] v) = f v
    simp [LinearMap.liftBaseChange_tmul]
  right_inv t := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro c v
    rw [LinearMap.liftBaseChange_tmul]
    change c • t ((1 : ℂ) ⊗ₜ[ℚ] v) = t (c ⊗ₜ[ℚ] v)
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem complexifyCochain_pullback {V W : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (g : V →ₗ[ℚ] W) (f : W →ₗ[ℚ] ℂ) :
    complexifyCochain (f.comp g) = (complexifyCochain f).comp (g.baseChange ℂ) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro c v
  change (f.comp g).liftBaseChange ℂ (c ⊗ₜ[ℚ] v) =
    f.liftBaseChange ℂ (g.baseChange ℂ (c ⊗ₜ[ℚ] v))
  rw [LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul]
  rfl

theorem literalCap_complexifyD (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (hn : 0<n) (j : ℕ) (a : filledRelativeComplexCochain x d n hn j) :
    complexifyCochain ((relativeCochainD _ j a).hom) =
     (complexifyCochain a.hom).comp (((filledRelativeQChains x d n hn).d (j+1) j).hom.baseChange ℂ) := by
  exact complexifyCochain_pullback _ _
#print axioms complexifyCochain
#print axioms literalCap_complexifyD
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20Actual
