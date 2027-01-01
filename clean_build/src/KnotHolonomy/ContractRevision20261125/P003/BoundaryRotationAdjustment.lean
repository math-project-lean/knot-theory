import KnotHolonomy.ContractRevision20261125.P003.BoundaryBaseRotationDiffeomorph
import KnotHolonomy.ContractRevision20261125.P003.BoundarySignedNormalLift

/-! Exact rotation adjustment from the derived signed orthogonal normal map
to its signed local-root lift. Both orientation branches use the same native
normal plane and have a smooth, explicitly invertible rotation adjustment. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryRotationAdjustment
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open BoundaryNativeEndFullChart BoundaryActualNormalIsometry
open BoundarySignedNormalLift BoundaryNormalReflection BoundaryBaseRotationDiffeomorph
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

def rotationAdjustment (reverse : Bool) (c r : Circle) : Circle :=
  if reverse then (c⁻¹*r)⁻¹ else c⁻¹*r

theorem signed_rotationAdjustment (reverse : Bool) (c r : Circle) (z : E2) :
    signedNormalMap reverse c (normalRotation (rotationAdjustment reverse c r) z) =
      signedNormalMap reverse r z := by
  cases reverse with
  | false =>
    change normalRotation c (normalRotation (c⁻¹*r) z) = normalRotation r z
    rw [← normalRotation_mul, mul_inv_cancel_left]
  | true =>
    change normalRotation c
      (normalConjugation (normalRotation (c⁻¹*r)⁻¹ z)) =
      normalRotation r (normalConjugation z)
    rw [normalConjugation_rotation, inv_inv, ← normalRotation_mul, mul_inv_cancel_left]

theorem productPhase_smoothAt (c r : normalBase → Circle) (b : normalBase)
    (hc : ContMDiffAt normalBaseModel (𝓡 1) ∞ c b)
    (hr : ContMDiffAt normalBaseModel (𝓡 1) ∞ r b) :
    ContMDiffAt normalBaseModel (𝓡 1) ∞ (fun a => c a * r a) b := by
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun c : Circle => (c : ℂ)) :=
    contMDiff_coe_sphere
  apply BoundaryNormalPhaseCircle.circle_contMDiffAt_of_coe normalBaseModel _ b
  have hmul : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2) := contDiff_mul
  have h := hmul.contMDiff.contMDiffAt.comp b
    ((hcoe.contMDiffAt.comp b hc).prodMk_space (hcoe.contMDiffAt.comp b hr))
  convert h using 1
  funext a
  simp only [Function.comp_apply,Circle.coe_mul]

theorem rotationAdjustment_smoothAt (reverse : Bool) (c r : normalBase → Circle)
    (b : normalBase) (hc : ContMDiffAt normalBaseModel (𝓡 1) ∞ c b)
    (hr : ContMDiffAt normalBaseModel (𝓡 1) ∞ r b) :
    ContMDiffAt normalBaseModel (𝓡 1) ∞
      (fun a => rotationAdjustment reverse (c a) (r a)) b := by
  have h := productPhase_smoothAt (fun a => (c a)⁻¹) r b
    (inversePhase_smoothAt c b hc) hr
  cases reverse with
  | false => exact h
  | true => exact inversePhase_smoothAt (fun a => (c a)⁻¹*r a) b h

#print axioms signed_rotationAdjustment
#print axioms rotationAdjustment_smoothAt

end KnotHolonomy.ContractRevision20261125.P003.BoundaryRotationAdjustment
