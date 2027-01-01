import P026CoordinateConnectionTransport
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Connection
universe u v w z
variable {X : Type u} {V : Type v} {W : Type w} {Z : Type z}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

theorem postcompose_isometry_derivative (F : X → V ≃ₗᵢ[ℝ] W) (L : W ≃ₗᵢ[ℝ] Z)
    (x : X) (hF : DifferentiableAt ℝ (fun y => (F y).toContinuousLinearEquiv.toContinuousLinearMap) x)
    (v : X) (a : V) :
    fderiv ℝ (fun y => ((F y).trans L).toContinuousLinearEquiv.toContinuousLinearMap) x v a =
      L (fderiv ℝ (fun y => (F y).toContinuousLinearEquiv.toContinuousLinearMap) x v a) := by
  let T := ContinuousLinearMap.compL ℝ V W Z L.toContinuousLinearEquiv.toContinuousLinearMap
  have h := T.hasFDerivAt.comp x hF.hasFDerivAt
  exact congrArg (fun D : X →L[ℝ] V →L[ℝ] Z => D v a) h.fderiv

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Connection
