import KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeSignedLift
import KnotHolonomy.ContractRevision20261125.P003.BoundaryFullNativeCover

/-! The signed-root formula with original end time allowed to vary. Its
fixed-time slice is the already verified original native 3D lift formula. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryFullSignedLift
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open BoundaryNativeEndChart BoundaryNativeEndFullChart BoundaryActualNormalIsometry
open BoundaryNormalOrthogonal BoundarySignedNormalLift BoundaryLocalRootLift
open BoundaryNativeSignedLift BoundaryNativeRotationDomain BoundaryFullNativeCover
open BoundaryBaseRotationDiffeomorph

variable {K : Representative} {d : ImmersedDisk K}

def fullSignedLift (G : Completion.Geometry d) (C : ASDGeometry.AdaptedNormalChart G)
    (side : Bool) (n : ℕ) (b₀ : normalBase)
    (O : normalBase → E2 ≃ₗᵢ[ℝ] E2) (reverse : Bool) (p : fullEndSource) : Model 4 :=
  assemble (fullEndChartDiffeomorph G C side (axisBasePoint (basePoint p)))
    (signedNormalMap reverse
      (localRoot n (phase (O b₀)) (phase (O (basePoint p)))) p.1.2)

theorem fullSignedLift_slice (G : Completion.Geometry d) (C : ASDGeometry.AdaptedNormalChart G)
    (side : Bool) (n : ℕ) (t : Completion.PositiveTime) (c : Circle)
    (O : normalBase → E2 ≃ₗᵢ[ℝ] E2) (reverse : Bool) (x : Source) :
    fullSignedLift G C side n (c,t) O reverse (x,t) =
      nativeSignedLift G C side n t c O reverse x := rfl

theorem fullSignedLift_normal_norm (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (n : ℕ) (b₀ : normalBase)
    (O : normalBase → E2 ≃ₗᵢ[ℝ] E2) (reverse : Bool) (p : fullEndSource) :
    ‖ASDGeometry.normalProjection (fullSignedLift G C side n b₀ O reverse p)‖ = ‖p.1.2‖ := by
  rw [fullSignedLift,normalProjection_assemble,signedNormalMap_norm]

theorem fullSignedLift_square (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) {n : ℕ} (hn : n ≠ 0)
    (b₀ : normalBase) (O : normalBase → E2 ≃ₗᵢ[ℝ] E2) (reverse : Bool) (p : fullEndSource)
    (hform : fullEndChartDiffeomorph G C side (fullNativeCover n p) =
      assemble (fullEndChartDiffeomorph G C side (axisBasePoint (basePoint p)))
        (O (basePoint p) (coverMap n p.1.2)))
    (hO : ∀ z, O (basePoint p) z = signedNormalMap reverse (phase (O (basePoint p))) z) :
    ASDGeometry.normalUniformizingCoordinates n (fullSignedLift G C side n b₀ O reverse p) =
      fullEndChartDiffeomorph G C side (fullNativeCover n p) := by
  rw [fullSignedLift,signedLocalRoot_four_square hn]
  rw [hO] at hform
  exact hform.symm

theorem fullSignedLift_deck (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (n : ℕ) (b₀ : normalBase)
    (O : normalBase → E2 ≃ₗᵢ[ℝ] E2) (reverse : Bool) (k : ℤ) (p : fullEndSource) :
    fullSignedLift G C side n b₀ O reverse (rotateNative (ASDAdjoint.deckCircle n k) p) =
      ASDAdjoint.deckCoordinates n (if reverse then -k else k)
        (fullSignedLift G C side n b₀ O reverse p) := by
  simp only [fullSignedLift,rotateNative,basePoint,ASDAdjoint.deckCoordinates,
    normalProjection_assemble,tangentialProjection_assemble]
  rw [signedNormalMap_deck]
  cases reverse <;> simp only [Bool.false_eq_true,ite_false,ite_true,deckCircle_neg]
  all_goals rfl

#print axioms fullSignedLift_square
#print axioms fullSignedLift_deck

end KnotHolonomy.ContractRevision20261125.P003.BoundaryFullSignedLift
