import TE03PureAWInputBoundary
import TE03PureAWOutputBoundary

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial BigOperators TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

/-- A morphism from the original rational coefficient object is
determined by the value on its real unit basis. -/
private theorem coefficient_hom_ext_one {N : ModuleCat.{0} ℚ}
    {f g : rationalCoefficient ⟶ N}
    (h : f (ULift.up (1:ℚ)) = g (ULift.up (1:ℚ))) : f = g := by
  ext a
  have ea : a = a.down • (ULift.up (1:ℚ) : rationalCoefficient) := by
    apply ULift.ext
    change a.down = a.down * 1
    simp
  calc
    f.hom a = a.down • f.hom (ULift.up (1:ℚ)) := by
      conv_lhs => rw [ea]
      exact map_smul f.hom _ _
    _ = a.down • g.hom (ULift.up (1:ℚ)) := congrArg (fun v : N => a.down • v) h
    _ = g.hom a := by
      conv_rhs => rw [ea]
      exact (map_smul g.hom _ _).symm

/-- Actual chain comparison in one bidegree on a genuine original
product generator. The two output boundaries are the literal
tensor products of the original factor differentials with identities. -/
theorem awBidegreeBoundary_on_unit (X Y : TopCat.{0}) (p q : ℕ)
    (s : originalSimplex (actualProduct X Y) (p+q+1)) :
    actualAWBidegree X Y p q
      ((chainComplexQ (actualProduct X Y)).d (p+q+1) (p+q)
        (originalUnit (actualProduct X Y) s)) =
    leftTensorBoundary X Y p q
        (awBidegreeFrom X Y (raisedFront p q) (raisedBack p q)
          (originalUnit (actualProduct X Y) s)) +
      ((-1:ℤ)^p) • rightTensorBoundary X Y p q
        (awBidegreeFrom X Y (awFront p (q+1)) (awBack p (q+1))
          (originalUnit (actualProduct X Y) s)) := by
  rw [inputBoundaryAtUnit, leftBoundaryAtUnit, rightBoundaryAtUnit]
  exact actualProductGeneratorSplice X Y p q s

/-- The actual boundary identity of the original unnormalized rational
AW components as equal linear maps, not only on chosen cycles.  The
raised left face uses the literal source degree p+q+1, avoiding an
arbitrary cast to (p+1)+q. The Koszul sign is the original (-1)^p. -/
theorem awBidegreeBoundary (X Y : TopCat.{0}) (p q : ℕ) :
    (chainComplexQ (actualProduct X Y)).d (p+q+1) (p+q) ≫
        actualAWBidegree X Y p q =
      (awBidegreeFrom X Y (raisedFront p q) (raisedBack p q) ≫
        leftTensorBoundary X Y p q) +
      ((-1:ℤ)^p) •
        (awBidegreeFrom X Y (awFront p (q+1)) (awBack p (q+1)) ≫
          rightTensorBoundary X Y p q) := by
  apply (TopCat.toSSet.obj (actualProduct X Y)).chainComplex_hom_ext
  intro s
  apply coefficient_hom_ext_one
  exact awBidegreeBoundary_on_unit X Y p q s

#print axioms awBidegreeBoundary_on_unit
#print axioms awBidegreeBoundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
