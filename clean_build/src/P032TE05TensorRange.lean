import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.Contraction

/-! Concrete tensor images of constructed idempotents, including the actual
dual tensor map. The idempotence equations are discharged by the B/H/L maps. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
namespace TensorRange

variable {V W : Type} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]

def inclusion (P : V →ₗ[ℚ] V) (Q : W →ₗ[ℚ] W) :
    LinearMap.range P ⊗[ℚ] LinearMap.range Q →ₗ[ℚ] V ⊗[ℚ] W :=
  TensorProduct.map (LinearMap.range P).subtype (LinearMap.range Q).subtype

def retraction (P : V →ₗ[ℚ] V) (Q : W →ₗ[ℚ] W) :
    V ⊗[ℚ] W →ₗ[ℚ] LinearMap.range P ⊗[ℚ] LinearMap.range Q :=
  TensorProduct.map P.rangeRestrict Q.rangeRestrict

theorem inclusion_retraction (P : V →ₗ[ℚ] V) (Q : W →ₗ[ℚ] W) :
    (inclusion P Q).comp (retraction P Q) = TensorProduct.map P Q := by
  apply TensorProduct.ext'
  intro v w
  rfl

theorem retraction_inclusion (P : V →ₗ[ℚ] V) (Q : W →ₗ[ℚ] W)
    (hP : ∀ v, P (P v) = P v) (hQ : ∀ w, Q (Q w) = Q w) :
    (retraction P Q).comp (inclusion P Q) = LinearMap.id := by
  apply TensorProduct.ext'
  rintro ⟨v, v', rfl⟩ ⟨w, w', rfl⟩
  change P.rangeRestrict (P v') ⊗ₜ[ℚ] Q.rangeRestrict (Q w') =
    (⟨P v', ⟨v',rfl⟩⟩ : LinearMap.range P) ⊗ₜ[ℚ]
      (⟨Q w', ⟨w',rfl⟩⟩ : LinearMap.range Q)
  congr 1
  · exact Subtype.ext (hP v')
  · exact Subtype.ext (hQ w')

theorem projection_inclusion (P : V →ₗ[ℚ] V) (Q : W →ₗ[ℚ] W)
    (hP : ∀ v, P (P v) = P v) (hQ : ∀ w, Q (Q w) = Q w) (z) :
    TensorProduct.map P Q (inclusion P Q z) = inclusion P Q z := by
  rw [← inclusion_retraction]
  change inclusion P Q (retraction P Q (inclusion P Q z)) = _
  have h := LinearMap.congr_fun (retraction_inclusion P Q hP hQ) z
  exact congrArg (inclusion P Q) h

/-- The image of p tensor q is literally the tensor product of the images. -/
def imageEquiv (P : V →ₗ[ℚ] V) (Q : W →ₗ[ℚ] W)
    (hP : ∀ v, P (P v) = P v) (hQ : ∀ w, Q (Q w) = Q w) :
    LinearMap.range (TensorProduct.map P Q) ≃ₗ[ℚ]
      LinearMap.range P ⊗[ℚ] LinearMap.range Q where
  toFun z := retraction P Q z.val
  invFun z := ⟨inclusion P Q z,
    ⟨inclusion P Q z, projection_inclusion P Q hP hQ z⟩⟩
  left_inv z := by
    apply Subtype.ext
    rcases z with ⟨z,v,rfl⟩
    change inclusion P Q (retraction P Q (TensorProduct.map P Q v)) =
      TensorProduct.map P Q v
    rw [← inclusion_retraction]
    change inclusion P Q (retraction P Q
      (inclusion P Q (retraction P Q v))) = inclusion P Q (retraction P Q v)
    exact congrArg (inclusion P Q)
      (LinearMap.congr_fun (retraction_inclusion P Q hP hQ) (retraction P Q v))
  right_inv z := LinearMap.congr_fun (retraction_inclusion P Q hP hQ) z
  map_add' a b := map_add _ _ _
  map_smul' a b := map_smul _ _ _

@[simp] theorem imageEquiv_apply (P : V →ₗ[ℚ] V) (Q : W →ₗ[ℚ] W)
    (hP : ∀ v, P (P v) = P v) (hQ : ∀ w, Q (Q w) = Q w)
    (z : LinearMap.range (TensorProduct.map P Q)) :
    imageEquiv P Q hP hQ z = retraction P Q z.val := rfl

@[simp] theorem imageEquiv_symm_val (P : V →ₗ[ℚ] V) (Q : W →ₗ[ℚ] W)
    (hP : ∀ v, P (P v) = P v) (hQ : ∀ w, Q (Q w) = Q w)
    (z : LinearMap.range P ⊗[ℚ] LinearMap.range Q) :
    ((imageEquiv P Q hP hQ).symm z).val = inclusion P Q z := rfl

#print axioms imageEquiv
end TensorRange
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
