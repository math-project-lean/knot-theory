import P032TE05TensorContraction
import P032TE05ThreeSummands
import P032TE05OriginalQuotient

/-! The actual signed tensor complex retracts to a zero-differential
homology summand. Its full second cohomology is the dual of all three
literal tensor summands. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
open TE03.PureAW
open TE04.CohomologyReceiver
open QuotientDuality
open KnotHolonomy.Topology.SingularLoopClass

theorem homologyTensorPBlock_left_zero (X Y : TopCat.{0}) (p q : ℕ) :
    (leftTensorBoundary X Y p q).hom.comp (homologyTensorPBlock X Y (p+1) q) = 0 := by
  apply TensorProduct.ext'
  intro a b
  change (chainComplexQ X).d (p+1) p (chainHomologyPart (chainComplexQ X) (p+1) a)
    ⊗ₜ[ℚ] chainHomologyPart (chainComplexQ Y) q b = 0
  rw [d_chainHomologyPart, TensorProduct.zero_tmul]

theorem homologyTensorPBlock_right_zero (X Y : TopCat.{0}) (p q : ℕ) :
    (rightTensorBoundary X Y p q).hom.comp (homologyTensorPBlock X Y p (q+1)) = 0 := by
  apply TensorProduct.ext'
  intro a b
  change chainHomologyPart (chainComplexQ X) p a ⊗ₜ[ℚ]
    (chainComplexQ Y).d (q+1) q (chainHomologyPart (chainComplexQ Y) (q+1) b) = 0
  rw [d_chainHomologyPart, TensorProduct.tmul_zero]

theorem homologyTensor_d_projection (X Y : TopCat.{0}) (n : ℕ)
    (z : awTotal X Y (n+1)) :
    awTotalBoundary X Y n (homologyTensorPTotal X Y (n+1) z) = 0 := by
  apply DFinsupp.ext
  intro b
  change awTotalComponent X Y n b
    (awTotalBoundary X Y n (homologyTensorPTotal X Y (n+1) z)) = 0
  rw [boundary_coordinate, homologyTensorPTotal_component, homologyTensorPTotal_component]
  have hL := LinearMap.congr_fun (homologyTensorPBlock_left_zero X Y b.1.1 b.1.2)
    (awTotalComponent X Y (n+1) (leftSourceIndex b) z)
  have hR := LinearMap.congr_fun (homologyTensorPBlock_right_zero X Y b.1.1 b.1.2)
    (awTotalComponent X Y (n+1) (rightSourceIndex b) z)
  change (leftTensorBoundary X Y b.1.1 b.1.2)
      (homologyTensorPBlock X Y (b.1.1+1) b.1.2 _) +
    ((-1:ℤ)^b.1.1) • (rightTensorBoundary X Y b.1.1 b.1.2)
      (homologyTensorPBlock X Y b.1.1 (b.1.2+1) _) = 0
  rw [show (leftTensorBoundary X Y b.1.1 b.1.2)
    (homologyTensorPBlock X Y (b.1.1+1) b.1.2 _) = 0 from hL]
  rw [show (rightTensorBoundary X Y b.1.1 b.1.2)
    (homologyTensorPBlock X Y b.1.1 (b.1.2+1) _) = 0 from hR]
  simp

theorem homologyTensor_projection_d (X Y : TopCat.{0}) (n : ℕ)
    (z : awTotal X Y (n+1)) :
    homologyTensorPTotal X Y n (awTotalBoundary X Y n z) = 0 := by
  have h := congrArg (fun f : awTotal X Y (n+1) ⟶ awTotal X Y n => f z)
    (homologyTensorPTotal_commutes X Y n)
  exact h.symm.trans (homologyTensor_d_projection X Y n z)

/-- Every equation is proved from the actual B/H/L construction. -/
def homologyTensorTwoContraction (X Y : TopCat.{0}) :
    ProjectionContraction ((awTotalComplex X Y).d 2 1).hom
      ((awTotalComplex X Y).d 3 2).hom where
  P := (homologyTensorPTotal X Y 2).hom
  Hlow := (homologyTensorHAdj X Y 1).hom
  Hhigh := (homologyTensorHAdj X Y 2).hom
  idempotent z := congrArg (fun M : awTotalComplex X Y ⟶ awTotalComplex X Y => M.f 2 z)
    (homologyTensorP_idempotent X Y)
  d_projection z := by
    rw [awTotalComplex_d]
    exact homologyTensor_d_projection X Y 1 z
  projection_d z := by
    rw [awTotalComplex_d]
    exact homologyTensor_projection_d X Y 2 z
  homotopy z := by
    rw [awTotalComplex_d, awTotalComplex_d]
    exact homologyTensorContraction_succ X Y 1 z

#print axioms homologyTensorTwoContraction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
