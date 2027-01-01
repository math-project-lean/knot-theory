import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21NativeTwoPlaneDetAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import KnotHolonomy.ContractRevision20261110.SourceOriginalOutgoingNormalOrientation
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalComparison
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry ASDNormalConventions
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PositiveAxisPoint
open KnotHolonomy.Family.KnotTubeMap
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (anchor : Circle)


open KnotHolonomy.ContractRevision20261110.SourceOriginalOutgoingNormalOrientation

def originalNormalBlockDet : ℝ :=
  let A := originalNormalDerivativeBlock S anchor
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  (A (e 0)) 0 * (A (e 1)) 1 - (A (e 0)) 1 * (A (e 1)) 0

theorem originalNormalBlockDet_pos (hS : S.GeometryConditions)
    (hPositive : PositiveNormalConvention S) : 0 < originalNormalBlockDet S anchor := by
  have hz : 0 < positiveEndCoordinates anchor 1 := by norm_num [positiveEndCoordinates]
  have h := actualOriginalOutgoingEndNormalTransition_positive S hS hPositive (positiveEndCoordinates anchor) hz
  dsimp only at h
  rw [positiveEndCoordinates_surface] at h
  unfold originalNormalBlockDet originalNormalDerivativeBlock
  rw [hS.atlasReduction.1 (positiveAxisSurface (d := d) anchor)]
  exact h

theorem actualOriginalNormalDerivativeBlock_bijective (hS : S.GeometryConditions)
    (hPositive : PositiveNormalConvention S) : Function.Bijective (originalNormalDerivativeBlock S anchor) := by
  have hi := nativeTwoPlane_positive_det_injective (originalNormalDerivativeBlock S anchor)
    (originalNormalBlockDet_pos S anchor hS hPositive)
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

def actualOriginalNormalDerivativeEquiv (hS : S.GeometryConditions)
    (hPositive : PositiveNormalConvention S) : Model 2 ≃L[ℝ] Model 2 :=
  ContinuousLinearEquiv.ofBijective (originalNormalDerivativeBlock S anchor)
    (LinearMap.ker_eq_bot.mpr (actualOriginalNormalDerivativeBlock_bijective S anchor hS hPositive).1)
    (LinearMap.range_eq_top.mpr (actualOriginalNormalDerivativeBlock_bijective S anchor hS hPositive).2)


theorem actualOriginalNormalDerivativeEquiv_coe (hS : S.GeometryConditions)
    (hPositive : PositiveNormalConvention S) :
    (actualOriginalNormalDerivativeEquiv S anchor hS hPositive).toContinuousLinearMap =
      originalNormalDerivativeBlock S anchor := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalComparison
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalComparison.originalNormalBlockDet_pos
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalComparison.actualOriginalNormalDerivativeEquiv
