import Rotation986DetV3
noncomputable section
set_option autoImplicit false
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry986
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldDeckDifferential
open KnotHolonomy.ContractRevision20261109.SourceNormalDeckAlgebra
open GG06 GG06.Rescue809 GG01 GG25Canonical

theorem normalRotation986_det (c:Circle) : (normalRotation c).toLinearEquiv.toLinearMap.det=1 := by
  let e:=Complex.orthonormalBasisOneI.repr.toLinearEquiv
  change LinearMap.det (e.toLinearMap.comp ((rotation c).toLinearEquiv.toLinearMap.comp e.symm.toLinearMap))=1
  exact (LinearMap.det_conj _ e).trans (rotation986_det c)

theorem tangent986_split (z:Model 4):
    tangentialProjection z=z-normalInclusion (normalProjection z) := by
  ext i
  fin_cases i <;>
    simp [tangentialProjection,normalInclusion,normalProjection,
      EuclideanSpace.basisFun_apply,PiLp.inner_apply]

theorem actual986_deck_det (n:ℕ) (k:ℤ) : (actualDeckLinear n k).det=1 := by
  let J:=originalSplitE4
  let T:axisPlane × E2→ₗ[ℝ]axisPlane × E2 :=
    (LinearMap.id : axisPlane→ₗ[ℝ]axisPlane).prodMap (normalRotation (deckCircle n k)).toLinearEquiv.toLinearMap
  have he:(actualDeckLinear n k).toLinearMap=J.toLinearMap.comp (T.comp J.symm.toLinearMap) := by
    apply LinearMap.ext
    intro z
    change tangentialProjection z+normalInclusion (normalRotation (deckCircle n k) (normalProjection z)) =
      (z-normalInclusion (normalProjection z))+normalInclusion (normalRotation (deckCircle n k) (normalProjection z))
    rw [tangent986_split]
  change (actualDeckLinear n k).toLinearMap.det=1
  rw [he]
  apply (LinearMap.det_conj T J.toLinearEquiv).trans
  change LinearMap.det ((LinearMap.id : axisPlane→ₗ[ℝ]axisPlane).prodMap (normalRotation (deckCircle n k)).toLinearEquiv.toLinearMap)=1
  rw [LinearMap.det_prodMap,LinearMap.det_id,one_mul,normalRotation986_det]

theorem retained986_deck_det (n:ℕ) (a:ZMod n):
    (retained949Deck n a).toLinearMap.det=1 := actual986_deck_det n (a.val:ℤ)
#print axioms normalRotation986_det
#print axioms tangent986_split
#print axioms actual986_deck_det
#print axioms retained986_deck_det
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry986
