import KnotHolonomy.P002I02.OriginalNativeAdjointFrames
import KnotHolonomy.P002I02.OriginalAdjointLie

/-! The native adjoint data on the concrete original atlas use exactly the
original traceless skew-Hermitian Frobenius colour model, its actual
commutator, original isotropy, and original physical transition isometries. -/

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
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261117.SourceForward0306

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

abbrev OriginalNativeColour (_i : (originalNativeAtlas S).Chart) : Type := AdjointModel

def originalNativeAdjoint : NativeAdjointData (originalNativeAtlas S) (OriginalNativeColour S) where
  finiteDimensional := fun _ => inferInstance
  dimension := fun _ => originalAdjointModel_finrank
  bracket := fun _ => originalAdjointBracket
  bracket_skew := fun _ => originalAdjointBracket_skew
  bracket_jacobi := fun _ => originalAdjointBracket_jacobi
  deck := fun i g => (originalNativeColourDeck S i g).toContinuousLinearEquiv
  deck_zero := originalNativeColourDeck_zero S
  deck_add := originalNativeColourDeck_add S
  deck_inner := fun i g v w => (originalNativeColourDeck S i g).inner_map_map v w
  deck_bracket := originalNativeColourDeck_commutator S
  orientationForm := fun _ => originalAdjointOrientationForm
  orientation_nonzero := fun _ => originalAdjointOrientationForm_nonzero
  deck_orientation := fun i g v => originalAdjointOrientationForm_map
    (originalNativeColourDeck S i g) (originalNativeColourDeck_commutator S i g) v
  transition := fun F x => (F.linear x).toContinuousLinearEquiv
  transition_smooth := fun F => F.linear_smooth
  transition_inner := fun F x _ v w => (F.linear x).inner_map_map v w
  transition_bracket := originalNativeArrow_commutator S

theorem originalNativeAdjoint_transition (F : OriginalNativeArrow S) (x : Model 4) :
    (originalNativeAdjoint S).transition F x = (F.linear x).toContinuousLinearEquiv := rfl

theorem originalNativeAdjoint_deck_intCast (p : Completion.Surface d) (k : ℤ) :
    (originalNativeAdjoint S).deck (Sum.inl p) (k : ZMod nu) =
      ((S.atlas.charts p).isotropy k).toContinuousLinearEquiv := by
  change (originalNativeColourDeck S (Sum.inl p) (k : ZMod nu)).toContinuousLinearEquiv = _
  rw [originalNativeColourDeck_intCast]

theorem originalNativeAdjoint_bracket (i : (originalNativeAtlas S).Chart) (a b : AdjointModel) :
    (originalNativeAdjoint S).bracket i a b = originalAdjointBracket a b := rfl

#print axioms originalNativeAdjoint
#print axioms originalNativeAdjoint_deck_intCast

end KnotHolonomy.P002I02
