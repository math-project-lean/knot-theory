import P053OriginalNativeInvolutiveCore
import P053OriginalNativeArrowEncoding

/-! Exactly involutive inverse for the same original native atlas and raw
arrow type. The fixed encoding is proved to exist for the actual model and
colour spaces; it is not a new input. Every geometric inverse value is
unchanged on the full actual source, while all off-domain total extensions
are recovered exactly after two applications. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261117.SourceForward0306

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

/-- The final inverse has only the original S and original arrow as inputs. -/
def originalNativeInvolutiveInverse (F : OriginalNativeArrow S) : OriginalNativeArrow S :=
  originalNativeInvolutiveInverseWith S originalNativeArrowEncoding F

@[simp] theorem originalNativeInvolutiveInverse_source (F : OriginalNativeArrow S) :
    (originalNativeAtlas S).sourceChart (originalNativeInvolutiveInverse S F) =
      (originalNativeAtlas S).targetChart F := rfl

@[simp] theorem originalNativeInvolutiveInverse_target (F : OriginalNativeArrow S) :
    (originalNativeAtlas S).targetChart (originalNativeInvolutiveInverse S F) =
      (originalNativeAtlas S).sourceChart F := rfl

@[simp] theorem originalNativeInvolutiveInverse_domain (F : OriginalNativeArrow S) :
    (originalNativeAtlas S).arrowDomain (originalNativeInvolutiveInverse S F) =
      F.change.target := rfl

/-- Literal equality of the entire raw arrow, not equality of germs. -/
theorem originalNativeInvolutiveInverse_involutive :
    Function.Involutive (originalNativeInvolutiveInverse S) :=
  originalNativeInvolutiveInverseWith_involutive S originalNativeArrowEncoding

theorem originalNativeInvolutiveInverse_mem (F : OriginalNativeArrow S)
    (x : Model 4) (hx : x ∈ (originalNativeAtlas S).arrowDomain F) :
    (originalNativeAtlas S).arrow F x ∈
      (originalNativeAtlas S).arrowDomain (originalNativeInvolutiveInverse S F) :=
  originalNativeInvolutiveInverseWith_mem S originalNativeArrowEncoding F x hx

theorem originalNativeInvolutiveInverse_apply (F : OriginalNativeArrow S)
    (x : Model 4) (hx : x ∈ (originalNativeAtlas S).arrowDomain F) :
    (originalNativeAtlas S).arrow (originalNativeInvolutiveInverse S F)
      ((originalNativeAtlas S).arrow F x) = x :=
  originalNativeInvolutiveInverseWith_apply S originalNativeArrowEncoding F x hx

/-- The actual coordinate inverse is preserved on every target point. -/
theorem originalNativeInvolutiveInverse_coordinate_readback (F : OriginalNativeArrow S) :
    Set.EqOn (originalNativeInvolutiveInverse S F).change F.change.symm F.change.target :=
  originalNativeInvolutiveChange_apply S originalNativeArrowEncoding F

/-- The actual inverse colour field is preserved on every target point. -/
theorem originalNativeInvolutiveInverse_colour_readback (F : OriginalNativeArrow S) :
    Set.EqOn (originalNativeInvolutiveInverse S F).linear
      (fun y => (F.linear (F.change.symm y)).symm) F.change.target :=
  originalNativeInvolutiveLinear_apply S originalNativeArrowEncoding F

/-- Actual inverse fibre transport, with no extra colour law premise. -/
theorem originalNativeInvolutiveInverse_colour_inverse (F : OriginalNativeArrow S)
    (x : Model 4) (hx : x ∈ F.change.source) (a : ASDAdjoint.AdjointModel) :
    (originalNativeInvolutiveInverse S F).linear (F.change x) (F.linear x a) = a := by
  rw [originalNativeInvolutiveInverse_colour_readback S F (F.change.map_source hx)]
  change (F.linear (F.change.symm (F.change x))).symm (F.linear x a) = a
  rw [F.change.left_inv hx]
  exact (F.linear x).symm_apply_apply a

#print axioms originalNativeInvolutiveInverse
#print axioms originalNativeInvolutiveInverse_involutive
#print axioms originalNativeInvolutiveInverse_mem
#print axioms originalNativeInvolutiveInverse_apply
#print axioms originalNativeInvolutiveInverse_coordinate_readback
#print axioms originalNativeInvolutiveInverse_colour_readback
#print axioms originalNativeInvolutiveInverse_colour_inverse

end KnotHolonomy.P002I02
