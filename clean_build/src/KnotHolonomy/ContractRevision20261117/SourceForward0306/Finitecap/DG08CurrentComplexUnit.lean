import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentScalarExtension
import KnotHolonomy.Geometry.SurfaceHomology

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
open KnotHolonomy.Geometry.SurfaceHomology

/-- Literally the same expression for the complex coefficient as in the
retained H2CObject source: the lifted complex scalar module. -/
abbrev complexCoefficient : ModuleCat.{0} ℂ := ModuleCat.of ℂ (ULift.{0} ℂ)

def coefficientCast : rationalCoefficient.{0} ⟶ restrictComplex.obj complexCoefficient :=
  ModuleCat.ofHom (X := rationalCoefficient.{0}) (Y := restrictComplex.obj complexCoefficient)
    { toFun := fun q => ULift.up (q.down : ℂ)
      map_add' := by
        intro p q
        apply ULift.ext
        change ((p.down + q.down : ℚ) : ℂ) = (p.down : ℂ) + (q.down : ℂ)
        simp
      map_smul' := by
        intro r q
        apply ULift.ext
        change ((r * q.down : ℚ) : ℂ) = (r : ℂ) * (q.down : ℂ)
        exact Rat.cast_mul _ _ }

def complexUnitForward : complexify.obj rationalCoefficient.{0} ⟶ complexCoefficient :=
  fromRestriction coefficientCast

theorem complexUnitForward_tmul (a : ℂ) (q : rationalCoefficient.{0}) :
    complexUnitForward (a ⊗ₜ[ℚ] q) = ULift.up (a * (q.down : ℂ)) := rfl

def complexUnitInverse : complexCoefficient ⟶ complexify.obj rationalCoefficient.{0} :=
  ModuleCat.ofHom
    { toFun := fun z => z.down • ((1 : ℂ) ⊗ₜ[ℚ] ULift.up (1 : ℚ))
      map_add' := by intro z w; exact add_smul z.down w.down _
      map_smul' := by intro z w; exact mul_smul z w.down _ }

private theorem complexUnitPureTensor (a : ℂ) (q : rationalCoefficient.{0}) :
    (a * (q.down : ℂ)) • ((1:ℂ) ⊗ₜ[ℚ] ULift.up (1:ℚ)) = a ⊗ₜ[ℚ] q := by
  change ((a * (q.down : ℂ)) * 1) ⊗ₜ[ℚ] (ULift.up (1 : ℚ)) = a ⊗ₜ[ℚ] q
  rw [mul_one,mul_comm a]
  have h := TensorProduct.smul_tmul (R := ℚ) (R' := ℚ) q.down a (ULift.up (1:ℚ))
  change ((q.down : ℂ)*a) ⊗ₜ[ℚ] (ULift.up (1:ℚ)) =
    a ⊗ₜ[ℚ] (ULift.up (q.down*1)) at h
  simpa only [mul_one,ULift.up_down] using h

/-- Actual tensor extension sends the rational unit to the complex unit,
with no normalization ambiguity. -/
def complexUnitIso : complexify.obj rationalCoefficient.{0} ≅ complexCoefficient where
  hom := complexUnitForward
  inv := complexUnitInverse
  hom_inv_id := by
    apply complexify_hom_ext
    intro a q
    change complexUnitInverse (complexUnitForward (a ⊗ₜ[ℚ] q)) = a ⊗ₜ[ℚ] q
    rw [complexUnitForward_tmul]
    exact complexUnitPureTensor a q
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change complexUnitForward (z.down • ((1 : ℂ) ⊗ₜ[ℚ] ULift.up (1 : ℚ))) = z
    rw [map_smul,complexUnitForward_tmul]
    apply ULift.ext
    change z.down * (1 * ((1:ℚ) : ℂ)) = z.down
    simp

@[simp] theorem complexUnitIso_one (q : rationalCoefficient.{0}) :
    complexUnitIso.hom ((1:ℂ) ⊗ₜ[ℚ] q) = ULift.up (q.down : ℂ) := by
  change complexUnitForward ((1:ℂ) ⊗ₜ[ℚ] q) = _
  rw [complexUnitForward_tmul,one_mul]

#print axioms complexUnitIso_one
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
