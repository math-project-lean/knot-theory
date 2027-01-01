import P026FullCurvatureTransport
import P026CurvatureMetric
import P026FibrePieces

/-! Faithful adjoint curvature and the literal d+A commutator in each
original chart fibre. The fixed coordinate map changes neither its metric
nor its Lie bracket. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Curvature
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020 NativeCoverCoefficientCurvature
open NativeWeakCurvatureConstruction NativeAdjointCurvatureRecovery
open P026Connection P026ArrowCurvature Geometry.GG32Recovery Geometry.GG32Metric
open GG28Construction

local instance coordinateEndGroup : NormedAddCommGroup ModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance coordinateEndSpace : NormedSpace ℝ ModelEnd := ContinuousLinearMap.toNormedSpace
local instance coordinateCoeffGroup : NormedAddCommGroup (Model 4 →L[ℝ] ModelEnd) := ContinuousLinearMap.toNormedAddCommGroup
local instance coordinateCoeffSpace : NormedSpace ℝ (Model 4 →L[ℝ] ModelEnd) := ContinuousLinearMap.toNormedSpace

universe u
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem coordinateCurvature_zero (e : V ≃ₗᵢ[ℝ] AdjointModel) (z : Model 4) :
    coordinateCurvature e (0 : CoverCoefficients) z = 0 := by
  ext v
  change e.symm (curvatureRecovery (NativeCoverCoefficientCurvature.coverOperatorCurvature 0 z (v 0) (v 1))) = 0
  have h : NativeCoverCoefficientCurvature.coverOperatorCurvature (0 : CoverCoefficients) z (v 0) (v 1) = 0 := by
    ext a
    rw [NativeCoverCoefficientCurvature.coverOperatorCurvature_apply]
    simp
  rw [h]
  exact (congrArg e.symm (map_zero curvatureRecovery.toLinearMap)).trans e.symm.map_zero

/-- Original metric-skew coefficients force the recovered curvature to
have exactly their adjoint operator, in the actual original fibre. -/
theorem coordinateCurvature_operator_adjoint
    (e : V ≃ₗᵢ[ℝ] AdjointModel) (A : CoverCoefficients)
    (U : Set (Model 4)) (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (hmetric : ∀ x ∈ U, ∀ w a b, inner ℝ (A x w a) b + inner ℝ a (A x w b) = 0)
    (z : Model 4) (hz : z ∈ U) (v w : Model 4) (a : V) :
    operatorCurvature (conjugateCoefficients e A) z v w a =
      pullNativeBracket e (coordinateCurvature e A z ![v, w]) a := by
  have hAz := (hA.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hadj := adjoint_curvatureRecovery_of_skew _
    (operator_curvature_skew A U hU hA hmetric z hz v w)
  apply e.injective
  rw [conjugateCurvature_read e A z v w hAz, pullNativeBracket_read,
    coordinateCurvature_apply, LinearIsometryEquiv.apply_symm_apply]
  exact (congrArg (fun L : AdjointModel →L[ℝ] AdjointModel => L (e a)) hadj).symm

/-- The curvature acts by the same bracket in the actual chart-indexed
fibre, on the exact GG31 rank-zero covariant derivative. -/
theorem coordinateCurvature_commutator
    (e : V ≃ₗᵢ[ℝ] AdjointModel) (A : CoverCoefficients)
    (U : Set (Model 4)) (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (hmetric : ∀ x ∈ U, ∀ w a b, inner ℝ (A x w a) b + inner ℝ a (A x w b) = 0)
    (s : Model 4 → V) (hs : ContDiffOn ℝ ∞ s U)
    (z : Model 4) (hz : z ∈ U) (v w : Model 4) :
    localDerivative (conjugateCoefficients e A)
        (fun y => localDerivative (conjugateCoefficients e A) s y w) z v -
      localDerivative (conjugateCoefficients e A)
        (fun y => localDerivative (conjugateCoefficients e A) s y v) z w =
      pullNativeBracket e (coordinateCurvature e A z ![v, w]) (s z) := by
  have hnew := ((conjugateCoefficients_smooth e A U hA).contDiffAt
    (hU.mem_nhds hz)).differentiableAt (by simp)
  exact (direction_Cartan (conjugateCoefficients e A) s z v w
    (hs.contDiffAt (hU.mem_nhds hz)) hnew).trans
      (coordinateCurvature_operator_adjoint e A U hU hA hmetric z hz v w (s z))

#print axioms coordinateCurvature_zero
#print axioms coordinateCurvature_operator_adjoint
#print axioms coordinateCurvature_commutator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Curvature
