import P053OriginalNativeInvolutive
import P053OriginalNativeDeckArrow
import P053OriginalRegularNativeLift
import P053RawPacketLaws

/-! The actual raw retained groupoid and colour transport laws, including
full lift completeness. No orientation law is required or assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
namespace P053.RetainedPacket
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega)

def atlasLaws :
    P053RawPacket.AtlasLaws (originalNativeAtlas S) where
  identity := originalNativeIdentityArrow S
  identity_source := fun _ => rfl
  identity_target := fun _ => rfl
  identity_domain := fun _ => rfl
  identity_apply := fun _ _ _ => rfl
  inverse := originalNativeInvolutiveInverse S
  inverse_source := originalNativeInvolutiveInverse_source S
  inverse_target := originalNativeInvolutiveInverse_target S
  inverse_involutive := originalNativeInvolutiveInverse_involutive S
  inverse_mem := originalNativeInvolutiveInverse_mem S
  inverse_apply := originalNativeInvolutiveInverse_apply S
  compose := originalNativeComposeArrow S
  compose_source := originalNativeComposeArrow_source S
  compose_target := originalNativeComposeArrow_target S
  compose_mem := originalNativeComposeArrow_mem S
  compose_apply := fun F G h x _ _ => originalNativeComposeArrow_apply S F G h x
  deckArrow := originalNativeDeckArrow S
  deckArrow_source := originalNativeDeckArrow_source S
  deckArrow_target := originalNativeDeckArrow_target S
  deckArrow_domain := originalNativeDeckArrow_domain S
  deckArrow_apply := fun i g x _ => originalNativeDeckArrow_apply S i g x
  lift_complete := originalNativeAtlas_lift_complete S

theorem colour_cast {i j : (originalNativeAtlas S).Chart} (h : i = j)
    (v : OriginalNativeColour S i) : nativeFibreCast (OriginalNativeColour S) h v = v := by
  cases h
  rfl

def adjointLaws : P053RawPacket.AdjointLaws (originalNativeAtlas S) (atlasLaws S)
    (OriginalNativeColour S) (originalNativeAdjoint S) where
  identity := by
    intro i z hz v
    simp only [colour_cast]
    rfl
  inverse := by
    intro a z hz v
    simp only [colour_cast]
    exact originalNativeInvolutiveInverse_colour_inverse S a z hz v
  compose := by
    intro a b h z hz hb v
    simp only [colour_cast]
    rfl
  deck := by
    intro i g z hz v
    simp only [colour_cast]
    rfl

#print axioms atlasLaws
#print axioms adjointLaws
end P053.RetainedPacket
