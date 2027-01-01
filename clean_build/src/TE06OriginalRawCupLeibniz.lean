import TE06OriginalRawAWCup
import TE06OriginalCrossAtGrade

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

def originalRawCrossAt (X Y : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional Y c.1.2) :
    RationalFunctional (actualProduct X Y) r :=
  (tensorRationalFunctional X Y c.1.1 c.1.2 a b).comp
    ((awTotalComponent X Y r c).comp ((actualAWChainMap X Y).f r).hom)

def originalRawCupAt (X : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional X c.1.2) :
    RationalFunctional X r :=
  originalRationalPull (originalDiagonal X) r (originalRawCrossAt X X r c a b)

private theorem tensor_eval_left_d (X Y : TopCat.{0}) (p q : ℕ)
    (a : RationalFunctional X p) (b : RationalFunctional Y q) (z : awTarget X Y (p+1) q) :
    tensorRationalFunctional X Y p q a b (leftTensorBoundary X Y p q z) =
      tensorRationalFunctional X Y (p+1) q (originalRationalDelta X p a) b z := by
  have h : (tensorRationalFunctional X Y p q a b).comp (leftTensorBoundary X Y p q).hom =
      tensorRationalFunctional X Y (p+1) q (originalRationalDelta X p a) b := by
    apply TensorProduct.ext'
    intro u v
    simp only [LinearMap.comp_apply, leftTensorBoundary, ModuleCat.hom_ofHom,
      TensorProduct.map_tmul, LinearMap.id_apply]
    change tensorRationalFunctional X Y p q a b (((chainComplexQ X).d (p+1) p u) ⊗ₜ[ℚ] v) =
      tensorRationalFunctional X Y (p+1) q (originalRationalDelta X p a) b (u ⊗ₜ[ℚ] v)
    rw [tensorRationalFunctional_pure, tensorRationalFunctional_pure]
    rfl
  exact congrArg (fun f : awTarget X Y (p+1) q →ₗ[ℚ] ℚ => f z) h

private theorem tensor_eval_right_d (X Y : TopCat.{0}) (p q : ℕ)
    (a : RationalFunctional X p) (b : RationalFunctional Y q) (z : awTarget X Y p (q+1)) :
    tensorRationalFunctional X Y p q a b (rightTensorBoundary X Y p q z) =
      tensorRationalFunctional X Y p (q+1) a (originalRationalDelta Y q b) z := by
  have h : (tensorRationalFunctional X Y p q a b).comp (rightTensorBoundary X Y p q).hom =
      tensorRationalFunctional X Y p (q+1) a (originalRationalDelta Y q b) := by
    apply TensorProduct.ext'
    intro u v
    simp only [LinearMap.comp_apply, rightTensorBoundary, ModuleCat.hom_ofHom,
      TensorProduct.map_tmul, LinearMap.id_apply]
    change tensorRationalFunctional X Y p q a b (u ⊗ₜ[ℚ] ((chainComplexQ Y).d (q+1) q v)) =
      tensorRationalFunctional X Y p (q+1) a (originalRationalDelta Y q b) (u ⊗ₜ[ℚ] v)
    rw [tensorRationalFunctional_pure, tensorRationalFunctional_pure]
    rfl
  exact congrArg (fun f : awTarget X Y p (q+1) →ₗ[ℚ] ℚ => f z) h

theorem originalRawCrossAt_leibniz (X Y : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional Y c.1.2) :
    originalRationalDelta (actualProduct X Y) r (originalRawCrossAt X Y r c a b) =
      originalRawCrossAt X Y (r+1) (leftSourceIndex c) (originalRationalDelta X c.1.1 a) b +
      ((-1 : ℤ)^c.1.1) •
        originalRawCrossAt X Y (r+1) (rightSourceIndex c) a (originalRationalDelta Y c.1.2 b) := by
  apply LinearMap.ext
  intro u
  let A := actualAWChainMap X Y
  let t : awTotal X Y (r+1) := A.f (r+1) u
  let L : awTarget X Y (c.1.1+1) c.1.2 := awTotalComponent X Y (r+1) (leftSourceIndex c) t
  let R : awTarget X Y c.1.1 (c.1.2+1) := awTotalComponent X Y (r+1) (rightSourceIndex c) t
  have hd := congrArg (fun F : (chainComplexQ (actualProduct X Y)).X (r+1) ⟶ awTotal X Y r =>
    F u) (A.comm (r+1) r)
  change (awTotalComplex X Y).d (r+1) r t =
    A.f r ((chainComplexQ (actualProduct X Y)).d (r+1) r u) at hd
  rw [awTotalComplex_d] at hd
  change tensorRationalFunctional X Y c.1.1 c.1.2 a b
      (awTotalComponent X Y r c (A.f r ((chainComplexQ (actualProduct X Y)).d (r+1) r u))) =
    tensorRationalFunctional X Y (c.1.1+1) c.1.2 (originalRationalDelta X c.1.1 a) b L +
      ((-1 : ℤ)^c.1.1) •
        tensorRationalFunctional X Y c.1.1 (c.1.2+1) a (originalRationalDelta Y c.1.2 b) R
  rw [← hd]
  have h : awTotalComponent X Y r c (awTotalBoundary X Y r t) =
      leftTensorBoundary X Y c.1.1 c.1.2 L + ((-1 : ℤ)^c.1.1) • rightTensorBoundary X Y c.1.1 c.1.2 R :=
    awTotalBoundary_component X Y r c t
  change tensorRationalFunctional X Y c.1.1 c.1.2 a b
      (awTotalComponent X Y r c (awTotalBoundary X Y r t)) = _
  calc
    _ = tensorRationalFunctional X Y c.1.1 c.1.2 a b
        (leftTensorBoundary X Y c.1.1 c.1.2 L +
          ((-1 : ℤ)^c.1.1) • rightTensorBoundary X Y c.1.1 c.1.2 R) :=
      congrArg (tensorRationalFunctional X Y c.1.1 c.1.2 a b) h
    _ = _ := by
      rw [map_add, map_zsmul, tensor_eval_left_d X Y c.1.1 c.1.2 a b L,
        tensor_eval_right_d X Y c.1.1 c.1.2 a b R]

theorem originalRawCupAt_leibniz (X : TopCat.{0}) (r : ℕ) (c : Bidegree r)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional X c.1.2) :
    originalRationalDelta X r (originalRawCupAt X r c a b) =
      originalRawCupAt X (r+1) (leftSourceIndex c) (originalRationalDelta X c.1.1 a) b +
      ((-1 : ℤ)^c.1.1) •
        originalRawCupAt X (r+1) (rightSourceIndex c) a (originalRationalDelta X c.1.2 b) := by
  unfold originalRawCupAt
  rw [← originalRationalPull_delta, originalRawCrossAt_leibniz]
  apply LinearMap.ext
  intro z
  rfl

#print axioms originalRawCrossAt_leibniz
#print axioms originalRawCupAt_leibniz

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
