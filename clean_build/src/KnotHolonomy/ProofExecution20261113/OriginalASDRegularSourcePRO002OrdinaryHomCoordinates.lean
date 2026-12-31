import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Analysis.Normed.Operator.Bilinear

noncomputable section
open Set Function ContinuousLinearMap
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomCoordinates

abbrev BodyHom := Model 4 →L[ℝ] ASDAdjoint.AdjointModel

local instance : NormedAddCommGroup BodyHom := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ BodyHom := ContinuousLinearMap.toNormedSpace

/-- Only the original rank-one currying equivalence and the already verified
twelve-coordinate fiber return are used here. -/
def bodyHomReturn : BodyValue →L[ℝ] BodyHom :=
  (continuousMultilinearCurryFin1 ℝ (Model 4) ASDAdjoint.AdjointModel).toContinuousLinearEquiv.toContinuousLinearMap.comp tensorBodyReturn

def bodyHomRead : BodyHom →L[ℝ] BodyValue :=
  tensorBodyRead.comp
    (continuousMultilinearCurryFin1 ℝ (Model 4) ASDAdjoint.AdjointModel).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem same_body_hom_read_recovers_all_twelve_values (v : BodyValue) :
    bodyHomRead (bodyHomReturn v) = v := by
  change tensorBodyRead ((continuousMultilinearCurryFin1 ℝ (Model 4) ASDAdjoint.AdjointModel).symm
    ((continuousMultilinearCurryFin1 ℝ (Model 4) ASDAdjoint.AdjointModel) (tensorBodyReturn v))) = v
  rw [LinearIsometryEquiv.symm_apply_apply, tensorBodyRead_return]

theorem same_body_hom_return_recovers_the_whole_rank_one_map (H : BodyHom) :
    bodyHomReturn (bodyHomRead H) = H := by
  change (continuousMultilinearCurryFin1 ℝ (Model 4) ASDAdjoint.AdjointModel)
    (tensorBodyReturn (tensorBodyRead
      ((continuousMultilinearCurryFin1 ℝ (Model 4) ASDAdjoint.AdjointModel).symm H))) = H
  rw [tensorBodyReturn_read, LinearIsometryEquiv.apply_symm_apply]

theorem same_body_hom_read_has_the_original_literal_coordinates
    (H : BodyHom) (r : Fin 3 × Fin 4) :
    (bodyHomRead H).ofLp r =
      (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr
        (H (EuclideanSpace.basisFun (Fin 4) ℝ r.2))
          (Fin.cast color_dimension.symm r.1) := by
  change (tensorBodyRead
    ((continuousMultilinearCurryFin1 ℝ (Model 4) ASDAdjoint.AdjointModel).symm H)).ofLp r = _
  rw [tensorBodyRead_has_all_twelve_literal_coordinates,
    continuousMultilinearCurryFin1_symm_apply]

/-- An actual affine tangent normalization acts on all four covector slots. -/
def affineBodyHomRead (L : Model 4 ≃L[ℝ] Model 4) : BodyHom →L[ℝ] BodyValue :=
  bodyHomRead.comp ((ContinuousLinearMap.compL ℝ (Model 4) (Model 4)
    ASDAdjoint.AdjointModel).flip L.toContinuousLinearMap)

def affineBodyHomReturn (L : Model 4 ≃L[ℝ] Model 4) : BodyValue →L[ℝ] BodyHom :=
  ((ContinuousLinearMap.compL ℝ (Model 4) (Model 4)
    ASDAdjoint.AdjointModel).flip L.symm.toContinuousLinearMap).comp bodyHomReturn

theorem same_affine_twelve_read_and_return_are_mutual_inverses
    (L : Model 4 ≃L[ℝ] Model 4) :
    (∀ H : BodyHom, affineBodyHomReturn L (affineBodyHomRead L H) = H) ∧
    (∀ v : BodyValue, affineBodyHomRead L (affineBodyHomReturn L v) = v) := by
  constructor
  · intro H
    change (bodyHomReturn (bodyHomRead (H.comp L.toContinuousLinearMap))).comp
      L.symm.toContinuousLinearMap = H
    rw [same_body_hom_return_recovers_the_whole_rank_one_map]
    ext w : 1
    exact congrArg H (L.apply_symm_apply w)
  · intro v
    change bodyHomRead (((bodyHomReturn v).comp L.symm.toContinuousLinearMap).comp
      L.toContinuousLinearMap) = v
    have h : ((bodyHomReturn v).comp L.symm.toContinuousLinearMap).comp
        L.toContinuousLinearMap = bodyHomReturn v := by
      ext w : 1
      exact congrArg (bodyHomReturn v) (L.symm_apply_apply w)
    rw [h, same_body_hom_read_recovers_all_twelve_values]

/-- This is a bounded finite-dimensional reconstruction, for either an
already admitted native field or a proposed local return. It says nothing
about membership in the original global Sobolev source. -/
theorem same_affine_hom_norm_is_controlled_by_its_original_twelve_values
    (L : Model 4 ≃L[ℝ] Model 4) (H : BodyHom) :
    ‖H‖ ≤ ‖affineBodyHomReturn L‖ * ‖affineBodyHomRead L H‖ := by
  simpa only [(same_affine_twelve_read_and_return_are_mutual_inverses L).1 H]
    using (affineBodyHomReturn L).le_opNorm (affineBodyHomRead L H)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
