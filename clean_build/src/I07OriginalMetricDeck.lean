import I07OriginalCoverDensity
import I07OriginalDeckAction

/-! Deck covariance for the same original full-cover metric, with its normal
connection shear retained. This is a geometric construction lemma, not an
assumed readback to a replacement metric. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalMetricDeck
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020
open NativeNormalCoverMetric NativeNormalCoverMetricRegularity
open I07OriginalDeckAction

theorem coordinateRotation_base (c : Circle) (z : Model 4) :
    baseCoordinates (coordinateRotation c z) = baseCoordinates z := by
  ext j
  fin_cases j <;> simp [baseCoordinates, coordinateRotation, tangentialProjection,
    normalInclusion, EuclideanSpace.inner_single_left, EuclideanSpace.basisFun_apply]

theorem coordinateRotation_normal (c : Circle) (z : Model 4) :
    normalProjection (coordinateRotation c z) = normalRotation c (normalProjection z) := by
  change normalProjection (tangentialProjection z +
    normalInclusion (normalRotation c (normalProjection z))) = _
  rw [map_add, normal_tangential, normal_inclusion, zero_add]

theorem quarterTurn_complex (v : E2) :
    Complex.orthonormalBasisOneI.repr.symm (quarterTurn v) =
      Complex.I * Complex.orthonormalBasisOneI.repr.symm v := by
  rw [Complex.orthonormalBasisOneI_repr_symm_apply,
    Complex.orthonormalBasisOneI_repr_symm_apply]
  apply Complex.ext <;> simp [quarterTurn, Complex.mul_re, Complex.mul_im]

theorem normalRotation_complex (c : Circle) (v : E2) :
    Complex.orthonormalBasisOneI.repr.symm (normalRotation c v) =
      (c : ℂ) * Complex.orthonormalBasisOneI.repr.symm v := by
  change Complex.orthonormalBasisOneI.repr.symm
    (Complex.orthonormalBasisOneI.repr
      (rotation c (Complex.orthonormalBasisOneI.repr.symm v))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem quarterTurn_normalRotation (c : Circle) (v : E2) :
    quarterTurn (normalRotation c v) = normalRotation c (quarterTurn v) := by
  apply Complex.orthonormalBasisOneI.repr.symm.injective
  rw [quarterTurn_complex, normalRotation_complex, normalRotation_complex,
    quarterTurn_complex]
  ring

theorem actualCoverMetricTensor_rotation (nu : ℕ) (b : SmoothMetric (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (c : Circle) (z u v : Model 4) :
    actualCoverMetricTensor nu b a (coordinateRotation c z)
        (coordinateRotation c u) (coordinateRotation c v) =
      actualCoverMetricTensor nu b a z u v := by
  simp only [actualCoverMetricTensor_apply, actualCoverMetricExtension]
  rw [coordinateRotation_base c z]
  simp only [coordinateRotation_base, coordinateRotation_normal, quarterTurn_normalRotation]
  congr 1
  simpa only [map_add, map_smul] using (normalRotation c).inner_map_map
    (normalProjection u + (a (baseCoordinates z) (baseCoordinates u) / (nu : ℝ)) •
      quarterTurn (normalProjection z))
    (normalProjection v + (a (baseCoordinates z) (baseCoordinates v) / (nu : ℝ)) •
      quarterTurn (normalProjection z))

theorem actualCoverMetricTensor_deck (nu : ℕ) (b : SmoothMetric (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (k : ZMod nu) (z u v : Model 4) :
    actualCoverMetricTensor nu b a (originalDeck nu k z)
        (originalDeck nu k u) (originalDeck nu k v) =
      actualCoverMetricTensor nu b a z u v :=
  actualCoverMetricTensor_rotation nu b a (deckCircle nu (k.val : ℤ)) z u v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalMetricDeck
