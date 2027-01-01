import P053E29OriginalIncomingPhysicalProjection
import P053E29OriginalQuotientAtlas
/-! The original incoming physical cap, now presented by its actual
full-space finite uniformizer. Every base point, deck and measure donor
remains the preserved P037/P039 object. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingPhysicalAtlas
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001
open P037IncomingGeometry P037IncomingDeckOrientation P037GlobalCalibration
open P037IncomingAuxiliary P037OriginalFlat
open P043RotationQuotientAtlas

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]

theorem linearAction_radial (k : ZMod n) (p : ActualIncomingNativeCap x d) :
    radialHomeomorph x d (finiteDeck x d k p)=
      originalLinearAction n k (radialHomeomorph x d p) := by
  have h : Semiconj (radialHomeomorph x d) (positiveDeck x d n)
      (incomingMetricRotationIsometry (deckCircle n 1)) :=
    nativeRotation_radial x d (deckCircle n 1)
  rw [finiteDeck,nativeFiniteDeck,nativeIterateHomeomorph_apply,
    originalLinearAction,linearIterate_value]
  exact h.iterate_right k.val p

theorem linearAction_zero (z : NativeE 4) : originalLinearAction n 0 z=z := by
  simp only [originalLinearAction,ZMod.val_zero,linearIterate]
  rfl

include x d in
theorem linearAction_add (k l : ZMod n) (z : NativeE 4) :
    originalLinearAction n (k+l) z=
      originalLinearAction n k (originalLinearAction n l z) := by
  obtain ⟨p,rfl⟩ := (radialHomeomorph x d).surjective z
  rw [← linearAction_radial x d n,finiteDeck_add,linearAction_radial x d n,
    linearAction_radial x d n]

def cover : LinearCover (ActualIncomingNativeCap x d) 4 n where
  positive := NeZero.pos n
  projection := P043IncomingPhysicalProjection.projection n x d
  deck := originalLinearAction n
  projection_continuous := P043IncomingPhysicalProjection.projection_continuous n x d
  projection_open := P043IncomingPhysicalProjection.projection_open n x d
  covers := P043IncomingPhysicalProjection.projection_surjective n x d
  deck_zero := linearAction_zero n
  deck_add := linearAction_add x d n
  projection_deck := P043IncomingPhysicalProjection.projection_deck n x d
  fibres := P043IncomingPhysicalProjection.projection_fibres n x d
  orientation := originalLinearAction_positive n

def atlas : NativeAtlasData (ActualIncomingNativeCap x d) :=
  P043RotationQuotientAtlas.atlas (cover x d n)

def laws : NativeAtlasLaws (atlas x d n) :=
  P043RotationQuotientAtlas.laws (cover x d n)

theorem projection_original (p : ActualIncomingNativeCap x d) :
    (atlas x d n).projection () (radialHomeomorph x d p)=
      physicalProjection x d n p := rfl

theorem order_original : (atlas x d n).order ()=n := rfl

theorem full_domain : (atlas x d n).domain ()=univ := rfl

#print axioms cover
#print axioms laws
#print axioms projection_original
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingPhysicalAtlas
