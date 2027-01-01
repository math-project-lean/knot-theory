import P032TE05TensorCoordinates
import Mathlib.Tactic.FinCases

/-! The degree-two family contains exactly (2,0), (1,1), and (0,2),
with explicit evaluation and inverse rather than a dimension comparison. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
open TE03.PureAW

def piThreeDescending (M : Fin 3 → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℚ (M i)] : ((i : Fin 3) → M i) ≃ₗ[ℚ] M 2 × (M 1 × M 0) where
  toFun f := (f 2, (f 1, f 0))
  invFun z := Fin.cases z.2.2 (Fin.cases z.2.1 (Fin.cases z.1 (fun i => Fin.elim0 i)))
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv z := rfl
  map_add' f g := rfl
  map_smul' a f := rfl

abbrev homologyTwoSummands (X Y : TopCat.{0}) :=
  (chainProjectionImage X 2 ⊗[ℚ] chainProjectionImage Y 0) ×
    ((chainProjectionImage X 1 ⊗[ℚ] chainProjectionImage Y 1) ×
      (chainProjectionImage X 0 ⊗[ℚ] chainProjectionImage Y 2))

def homologyTwoCoordinatesEquiv (X Y : TopCat.{0}) :
    homologyTensorCoordinates X Y 2 ≃ₗ[ℚ] homologyTwoSummands X Y :=
  (LinearEquiv.piCongrLeft ℚ (homologyTensorSummand X Y)
    (awIndexEquiv 2)).symm.trans
      (piThreeDescending (fun i : Fin 3 => homologyTensorSummand X Y (awIndexEquiv 2 i)))

theorem homologyTwoCoordinatesEquiv_apply (X Y : TopCat.{0})
    (z : homologyTensorCoordinates X Y 2) :
    homologyTwoCoordinatesEquiv X Y z =
      (z ⟨(2,0), rfl⟩, (z ⟨(1,1), rfl⟩, z ⟨(0,2), rfl⟩)) := rfl

def homologyTwoImageEquiv (X Y : TopCat.{0}) :
    LinearMap.range (homologyTensorPTotal X Y 2).hom ≃ₗ[ℚ] homologyTwoSummands X Y :=
  (homologyTensorImageEquiv X Y 2).trans (homologyTwoCoordinatesEquiv X Y)

#print axioms homologyTwoImageEquiv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
