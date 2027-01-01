import KnotHolonomy.P002I02.OriginalNativeTangent
import KnotHolonomy.P002I02.OriginalCoverMetricPullback
import KnotHolonomy.P002I02.OriginalCoverMetricAlgebra
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Actual local coordinate inverses on the original off-axis locus.
The integer-angle radius-preserving cover is kept literally. Its ordinary
inverse function theorem is applied to its proved injective derivative;
no local inverse or extra regularity is an input. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SingularAnalysis

theorem originalNormalCoordinateDerivative_injective (nu : ℕ) (hnu : nu ≠ 0)
    (z : Model 4) (hz : ASDGeometry.normalProjection z ≠ 0) :
    Function.Injective (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z) := by
  intro u v huv
  have he : fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  have hb : ASDGeometry.baseCoordinates (u - v) = 0 := by
    rw [← originalBaseCoordinates_uniformizing_fderiv nu z (u - v) hz, he]
    ext i
    fin_cases i <;> simp [ASDGeometry.baseCoordinates]
  have hn : ASDGeometry.normalProjection (u - v) = 0 := by
    apply NormalCone.coverMap_fderiv_injective hnu hz
    rw [← originalNormalProjection_uniformizing_fderiv nu z (u - v) hz, he, map_zero,
      map_zero]
  exact sub_eq_zero.mp (originalBaseNormal_joint_injective (u - v) hb hn)

def originalNormalCoordinateDerivativeEquiv (nu : ℕ) (hnu : nu ≠ 0)
    (z : Model 4) (hz : ASDGeometry.normalProjection z ≠ 0) : Model 4 ≃L[ℝ] Model 4 :=
  (LinearEquiv.ofBijective (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z).toLinearMap
    ⟨originalNormalCoordinateDerivative_injective nu hnu z hz,
      (LinearMap.injective_iff_surjective).mp
        (originalNormalCoordinateDerivative_injective nu hnu z hz)⟩).toContinuousLinearEquiv

theorem originalNormalCoordinateDerivativeEquiv_eq (nu : ℕ) (hnu : nu ≠ 0)
    (z : Model 4) (hz : ASDGeometry.normalProjection z ≠ 0) :
    (originalNormalCoordinateDerivativeEquiv nu hnu z hz).toContinuousLinearMap =
      fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z := by
  ext v
  rfl

def originalNormalCoordinateLocalMap (nu : ℕ) (hnu : nu ≠ 0)
    (z : Model 4) (hz : ASDGeometry.normalProjection z ≠ 0) :
    OpenPartialHomeomorph (Model 4) (Model 4) :=
  ((ASDGeometry.normalUniformizingCoordinates_contDiffAt nu hz).toOpenPartialHomeomorph
    (ASDGeometry.normalUniformizingCoordinates nu)
    (show HasFDerivAt (ASDGeometry.normalUniformizingCoordinates nu)
      (originalNormalCoordinateDerivativeEquiv nu hnu z hz).toContinuousLinearMap z from by
        rw [originalNormalCoordinateDerivativeEquiv_eq]
        exact ((ASDGeometry.normalUniformizingCoordinates_contDiffAt nu hz).differentiableAt
          (by simp)).hasFDerivAt) (by simp)).restrOpen
    {x | ASDGeometry.normalProjection x ≠ 0}
    (isOpen_ne.preimage ASDGeometry.normalProjection.continuous)

theorem originalNormalCoordinateLocalMap_apply (nu : ℕ) (hnu : nu ≠ 0)
    (z : Model 4) (hz : ASDGeometry.normalProjection z ≠ 0) (x : Model 4) :
    originalNormalCoordinateLocalMap nu hnu z hz x =
      ASDGeometry.normalUniformizingCoordinates nu x := rfl

theorem originalNormalCoordinateLocalMap_mem (nu : ℕ) (hnu : nu ≠ 0)
    (z : Model 4) (hz : ASDGeometry.normalProjection z ≠ 0) :
    z ∈ (originalNormalCoordinateLocalMap nu hnu z hz).source := by
  constructor
  · exact ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  · exact hz

theorem originalNormalCoordinateLocalMap_source (nu : ℕ) (hnu : nu ≠ 0)
    (z : Model 4) (hz : ASDGeometry.normalProjection z ≠ 0) :
    (originalNormalCoordinateLocalMap nu hnu z hz).source ⊆
      {x | ASDGeometry.normalProjection x ≠ 0} := fun _ hx => hx.2

theorem originalNormalCoordinateLocalMap_smooth (nu : ℕ) (hnu : nu ≠ 0)
    (z : Model 4) (hz : ASDGeometry.normalProjection z ≠ 0) :
    ContDiffOn ℝ ∞ (originalNormalCoordinateLocalMap nu hnu z hz)
      (originalNormalCoordinateLocalMap nu hnu z hz).source := by
  intro x hx
  exact (ASDGeometry.normalUniformizingCoordinates_contDiffAt nu hx.2).contDiffWithinAt

theorem originalNormalCoordinateLocalMap_smooth_inverse (nu : ℕ) (hnu : nu ≠ 0)
    (z : Model 4) (hz : ASDGeometry.normalProjection z ≠ 0) :
    ContDiffOn ℝ ∞ (originalNormalCoordinateLocalMap nu hnu z hz).symm
      (originalNormalCoordinateLocalMap nu hnu z hz).target := by
  let e := originalNormalCoordinateLocalMap nu hnu z hz
  intro y hy
  have hx := originalNormalCoordinateLocalMap_source nu hnu z hz (e.map_target hy)
  have hf := ASDGeometry.normalUniformizingCoordinates_contDiffAt nu hx
  exact (e.contDiffAt_symm hy
    (show HasFDerivAt e (originalNormalCoordinateDerivativeEquiv nu hnu (e.symm y) hx).toContinuousLinearMap
      (e.symm y) from by
        rw [originalNormalCoordinateDerivativeEquiv_eq]
        exact (hf.differentiableAt (by simp)).hasFDerivAt)
    hf).contDiffWithinAt

#print axioms originalNormalCoordinateDerivative_injective
#print axioms originalNormalCoordinateLocalMap_smooth_inverse

end KnotHolonomy.P002I02
