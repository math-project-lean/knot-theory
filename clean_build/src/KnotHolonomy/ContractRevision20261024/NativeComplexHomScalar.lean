import KnotHolonomy.ContractRevision20261024.NativeComplexLineCoordinates
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
The genuine complex Hom transition of two line bundles, restricted to the
real scalar field, is multiplication by the product of the target and
inverse-source transition coefficients. This is a pointwise identity of
the actual coordinate-change operator, not a choice of new frames.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeComplexHomScalar
open NativeComplexLineCoordinates

variable {B : Type*} [TopologicalSpace B] {E₁ E₂ : B → Type*}
  [∀ b, NormedAddCommGroup (E₁ b)] [∀ b, NormedSpace ℂ (E₁ b)]
  [∀ b, NormedAddCommGroup (E₂ b)] [∀ b, NormedSpace ℂ (E₂ b)]
  [TopologicalSpace (TotalSpace ℂ E₁)] [TopologicalSpace (TotalSpace ℂ E₂)]
  [FiberBundle ℂ E₁] [VectorBundle ℂ ℂ E₁]
  [FiberBundle ℂ E₂] [VectorBundle ℂ ℂ E₂]

theorem hom_coordChange_eq_lsmul
    (e₁ e₁' : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ E₁ → B))
    (e₂ e₂' : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ E₂ → B))
    [MemTrivializationAtlas e₁] [MemTrivializationAtlas e₁']
    [MemTrivializationAtlas e₂] [MemTrivializationAtlas e₂'] (b : B) :
    (Pretrivialization.continuousLinearMapCoordChange (RingHom.id ℂ) e₁ e₁' e₂ e₂' b).restrictScalars ℝ =
    (ContinuousLinearMap.lsmul ℝ ℂ)
      ((e₂.coordChangeL ℂ e₂' b) 1 * (e₁'.coordChangeL ℂ e₁ b) 1) := by
  apply ContinuousLinearMap.ext
  intro f
  apply ContinuousLinearMap.ext
  intro z
  change e₂.coordChangeL ℂ e₂' b (f (e₁'.coordChangeL ℂ e₁ b z)) =
    ((e₂.coordChangeL ℂ e₂' b) 1 * (e₁'.coordChangeL ℂ e₁ b) 1) * f z
  have h₁ := congrArg (fun g : ℂ →L[ℂ] ℂ => g z)
    (complexLineMap_eq_lsmul (e₁'.coordChangeL ℂ e₁ b).toContinuousLinearMap)
  have h₂ := congrArg (fun g : ℂ →L[ℂ] ℂ => g (f (e₁'.coordChangeL ℂ e₁ b z)))
    (complexLineMap_eq_lsmul (e₂.coordChangeL ℂ e₂' b).toContinuousLinearMap)
  change e₁'.coordChangeL ℂ e₁ b z = e₁'.coordChangeL ℂ e₁ b 1 * z at h₁
  change e₂.coordChangeL ℂ e₂' b (f (e₁'.coordChangeL ℂ e₁ b z)) =
    e₂.coordChangeL ℂ e₂' b 1 * f (e₁'.coordChangeL ℂ e₁ b z) at h₂
  rw [h₂, h₁]
  have hf := f.map_smul (e₁'.coordChangeL ℂ e₁ b 1) z
  change f (e₁'.coordChangeL ℂ e₁ b 1 * z) = e₁'.coordChangeL ℂ e₁ b 1 * f z at hf
  rw [hf, mul_assoc]

end KnotHolonomy.ContractRevision20261024.NativeComplexHomScalar
