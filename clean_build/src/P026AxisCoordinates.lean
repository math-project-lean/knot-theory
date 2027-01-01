import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17Data

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG33Coordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors ASDGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open GG17

def coordinateBasis (i : Fin 4) : Model 4 := EuclideanSpace.basisFun (Fin 4) ℝ i

theorem coordinateBasis_tangent_zero (nu : ℕ) (k : ℤ) :
    deckCoordinateCLM nu k (coordinateBasis 0) = coordinateBasis 0 := by
  rw [deckCoordinateCLM_apply]
  apply deck_axis_fixed
  ext i
  fin_cases i <;>
    simp [coordinateBasis,normalProjection,ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.inner_single_left]

theorem coordinateBasis_tangent_one (nu : ℕ) (k : ℤ) :
    deckCoordinateCLM nu k (coordinateBasis 1) = coordinateBasis 1 := by
  rw [deckCoordinateCLM_apply]
  apply deck_axis_fixed
  ext i
  fin_cases i <;>
    simp [coordinateBasis,normalProjection,ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.inner_single_left]

theorem normalRotation_coordinates (c : Circle) (v : Model 2) :
    CompatibleCover.normalRotation c v =
      !₂[(c : ℂ).re * v 0 - (c : ℂ).im * v 1,
        (c : ℂ).im * v 0 + (c : ℂ).re * v 1] := by
  ext i
  fin_cases i <;>
    simp [CompatibleCover.normalRotation,
      Complex.mul_re,Complex.mul_im,add_comm]

theorem coordinateBasis_normal_two (nu : ℕ) (k : ℤ) :
    deckCoordinateCLM nu k (coordinateBasis 2) =
      ((deckCircle nu k : ℂ).re) • coordinateBasis 2 +
      ((deckCircle nu k : ℂ).im) • coordinateBasis 3 := by
  rw [deckCoordinateCLM_apply,deckCoordinates_coordinates,normalRotation_coordinates]
  ext i
  fin_cases i <;>
    simp [coordinateBasis,normalProjection,ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.inner_single_left]

theorem coordinateBasis_normal_three (nu : ℕ) (k : ℤ) :
    deckCoordinateCLM nu k (coordinateBasis 3) =
      (-((deckCircle nu k : ℂ).im)) • coordinateBasis 2 +
      ((deckCircle nu k : ℂ).re) • coordinateBasis 3 := by
  rw [deckCoordinateCLM_apply,deckCoordinates_coordinates,normalRotation_coordinates]
  ext i
  fin_cases i <;>
    simp [coordinateBasis,normalProjection,ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.inner_single_left]

theorem normal_rotation_determinant_one (nu : ℕ) (k : ℤ) :
    (deckCircle nu k : ℂ).re * (deckCircle nu k : ℂ).re -
      (deckCircle nu k : ℂ).im * (-(deckCircle nu k : ℂ).im) = 1 := by
  have h := Circle.norm_coe (deckCircle nu k)
  have hh := Complex.sq_norm (deckCircle nu k : ℂ)
  rw [h] at hh
  simp only [Complex.normSq_apply] at hh
  nlinarith

#print axioms coordinateBasis_normal_two
#print axioms normal_rotation_determinant_one
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG33Coordinates
