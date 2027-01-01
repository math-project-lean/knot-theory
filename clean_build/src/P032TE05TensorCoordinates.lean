import P032TE05TensorProjection
import P032TE05TensorRange
import Mathlib.LinearAlgebra.Pi

/-! The full finite family of actual homology tensor summands, with explicit
inclusion and retraction on the original signed tensor total. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped TensorProduct DirectSum

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
open TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

abbrev chainProjectionImage (X : TopCat.{0}) (n : ℕ) :=
  LinearMap.range (chainHomologyPart (chainComplexQ X) n)

abbrev homologyTensorSummand (X Y : TopCat.{0}) {n : ℕ} (b : Bidegree n) :=
  chainProjectionImage X b.1.1 ⊗[ℚ] chainProjectionImage Y b.1.2

abbrev homologyTensorCoordinates (X Y : TopCat.{0}) (n : ℕ) :=
  (b : Bidegree n) → homologyTensorSummand X Y b

def homologyTensorToCoordinates (X Y : TopCat.{0}) (n : ℕ) :
    awTotal X Y n →ₗ[ℚ] homologyTensorCoordinates X Y n :=
  LinearMap.pi fun b =>
    (TensorRange.retraction (chainHomologyPart (chainComplexQ X) b.1.1)
      (chainHomologyPart (chainComplexQ Y) b.1.2)).comp (awTotalComponent X Y n b)

def homologyTensorFromCoordinates (X Y : TopCat.{0}) (n : ℕ) :
    homologyTensorCoordinates X Y n →ₗ[ℚ] awTotal X Y n :=
  (DirectSum.linearEquivFunOnFintype ℚ (Bidegree n) (awSummand X Y)).symm.toLinearMap.comp
    (LinearMap.pi fun b =>
      (TensorRange.inclusion (chainHomologyPart (chainComplexQ X) b.1.1)
        (chainHomologyPart (chainComplexQ Y) b.1.2)).comp (LinearMap.proj b))

theorem homologyTensorFromCoordinates_component (X Y : TopCat.{0}) (n : ℕ)
    (z : homologyTensorCoordinates X Y n) (b : Bidegree n) :
    awTotalComponent X Y n b (homologyTensorFromCoordinates X Y n z) =
      TensorRange.inclusion (chainHomologyPart (chainComplexQ X) b.1.1)
        (chainHomologyPart (chainComplexQ Y) b.1.2) (z b) := by
  exact congrFun ((DirectSum.linearEquivFunOnFintype ℚ (Bidegree n)
    (awSummand X Y)).apply_symm_apply
      (fun b => TensorRange.inclusion (chainHomologyPart (chainComplexQ X) b.1.1)
        (chainHomologyPart (chainComplexQ Y) b.1.2) (z b))) b

theorem homologyTensorToFrom (X Y : TopCat.{0}) (n : ℕ)
    (z : homologyTensorCoordinates X Y n) :
    homologyTensorToCoordinates X Y n (homologyTensorFromCoordinates X Y n z) = z := by
  funext b
  change TensorRange.retraction _ _
    (awTotalComponent X Y n b (homologyTensorFromCoordinates X Y n z)) = z b
  rw [homologyTensorFromCoordinates_component]
  exact LinearMap.congr_fun
    (TensorRange.retraction_inclusion _ _
      (chainHomologyPart_idempotent (chainComplexQ X) b.1.1)
      (chainHomologyPart_idempotent (chainComplexQ Y) b.1.2)) (z b)

theorem homologyTensorFromTo (X Y : TopCat.{0}) (n : ℕ) (z : awTotal X Y n) :
    homologyTensorFromCoordinates X Y n (homologyTensorToCoordinates X Y n z) =
      homologyTensorPTotal X Y n z := by
  apply DFinsupp.ext
  intro b
  change awTotalComponent X Y n b (homologyTensorFromCoordinates X Y n
    (homologyTensorToCoordinates X Y n z)) =
      awTotalComponent X Y n b (homologyTensorPTotal X Y n z)
  rw [homologyTensorFromCoordinates_component, homologyTensorPTotal_component]
  exact LinearMap.congr_fun (TensorRange.inclusion_retraction _ _)
    (awTotalComponent X Y n b z)

theorem homologyTensorProjection_from (X Y : TopCat.{0}) (n : ℕ)
    (z : homologyTensorCoordinates X Y n) :
    homologyTensorPTotal X Y n (homologyTensorFromCoordinates X Y n z) =
      homologyTensorFromCoordinates X Y n z := by
  rw [← homologyTensorFromTo, homologyTensorToFrom]

/-- All degree-n tensor homology summands, without discarding an endpoint. -/
def homologyTensorImageEquiv (X Y : TopCat.{0}) (n : ℕ) :
    LinearMap.range (homologyTensorPTotal X Y n).hom ≃ₗ[ℚ]
      homologyTensorCoordinates X Y n where
  toFun z := homologyTensorToCoordinates X Y n z.val
  invFun z := ⟨homologyTensorFromCoordinates X Y n z,
    ⟨homologyTensorFromCoordinates X Y n z, homologyTensorProjection_from X Y n z⟩⟩
  left_inv z := by
    apply Subtype.ext
    change homologyTensorFromCoordinates X Y n (homologyTensorToCoordinates X Y n z.val) = z.val
    rw [homologyTensorFromTo]
    rcases z with ⟨z,v,rfl⟩
    exact congrArg (fun M : awTotalComplex X Y ⟶ awTotalComplex X Y => M.f n v)
      (homologyTensorP_idempotent X Y)
  right_inv := homologyTensorToFrom X Y n
  map_add' a b := map_add _ _ _
  map_smul' a b := map_smul _ _ _

@[simp] theorem homologyTensorImageEquiv_apply (X Y : TopCat.{0}) (n : ℕ)
    (z : LinearMap.range (homologyTensorPTotal X Y n).hom) :
    homologyTensorImageEquiv X Y n z = homologyTensorToCoordinates X Y n z.val := rfl

@[simp] theorem homologyTensorImageEquiv_symm_val (X Y : TopCat.{0}) (n : ℕ)
    (z : homologyTensorCoordinates X Y n) :
    ((homologyTensorImageEquiv X Y n).symm z).val =
      homologyTensorFromCoordinates X Y n z := rfl

theorem homologyTensorImageEquiv_coordinate_inclusion (X Y : TopCat.{0}) (n : ℕ)
    (z : LinearMap.range (homologyTensorPTotal X Y n).hom) (b : Bidegree n) :
    TensorRange.inclusion (chainHomologyPart (chainComplexQ X) b.1.1)
      (chainHomologyPart (chainComplexQ Y) b.1.2)
      (homologyTensorImageEquiv X Y n z b) = awTotalComponent X Y n b z.val := by
  have h := congrArg Subtype.val ((homologyTensorImageEquiv X Y n).symm_apply_apply z)
  change homologyTensorFromCoordinates X Y n (homologyTensorImageEquiv X Y n z) = z.val at h
  exact (homologyTensorFromCoordinates_component X Y n
    (homologyTensorImageEquiv X Y n z) b).symm.trans
      (congrArg (awTotalComponent X Y n b) h)

#print axioms homologyTensorImageEquiv
#print axioms homologyTensorFromTo
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
