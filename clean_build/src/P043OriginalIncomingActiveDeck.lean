import P043OriginalIncomingCylinderTensor
import P053E29OriginalPhysicalCylinderOrbitTypes
import P043ManifoldDerivativeInvariant
import P043ModelDerivative
import P043ModelDerivativeFixedComposition

/-! The original finite incoming cylinder action restricts to its actual
open regular end and fixes the original physical point with all tangent
slots.  Its P012 reference parameter has exactly the integer deck readback. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingActiveDeck
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualIncomingNativeDeck001 SourceActualIncomingBoundaryNative001
open SourceActualIncomingBallNative001
open P037OriginalFlat P037OriginalProduct P037ActualNative P037ActualProductDeck
open P043OriginalIncomingCylinderTensor
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (n : ℕ) [NeZero n]
local notation "J" => SphereTimeModel
local notation "VT" => Model 3×ℝ
local notation "Deck" => incomingCylinderFiniteDiffeomorph n

def move (k : ZMod n) (p : active) : active :=
  ⟨((actualIncomingBoundaryRotation (deckCircle n (k.val : ℤ)) (parameter p).1).val,p.val.2),
    (actualIncomingBoundaryRotation (deckCircle n (k.val : ℤ)) (parameter p).1).property,
    p.property.2⟩

theorem move_value (k : ZMod n) (p : active) : (move n k p).val=Deck k p.val := by
  rw [incomingCylinder_action]
  apply Prod.ext
  · apply Subtype.ext
    rw [P043PhysicalCylinderProjection.Incoming.boundary_action_value,
      P043IncomingActionOrbitTypes.linearAction_actual]
    exact actualIncomingBoundaryRotation_value (deckCircle n (k.val : ℤ)) (parameter p).1
  · rfl

theorem maps_active (k : ZMod n) : MapsTo (Deck k) active active := by
  intro p hp
  rw [←move_value n k ⟨p,hp⟩]
  exact (move n k ⟨p,hp⟩).property

theorem move_smooth (k : ZMod n) : ContMDiff J J ∞ (move n k) := by
  apply (ContMDiff.subtypeVal_comp_iff active _).mp
  have he : (Subtype.val ∘ move n k)=(Deck k ∘ (Subtype.val : active→UnitS3×ℝ)) :=
    funext (move_value n k)
  rw [he]
  exact (Deck k).contMDiff.comp contMDiff_subtype_val

theorem move_derivative (k : ZMod n) (p : active) :
    (mfderiv J J (move n k) p : VT→L[ℝ]VT)=mfderiv J J (Deck k) p.val := by
  have he : (Subtype.val ∘ move n k) =ᶠ[𝓝 p] (Deck k ∘ (Subtype.val : active→UnitS3×ℝ)) :=
    Filter.Eventually.of_forall (move_value n k)
  have hd := he.mfderiv_eq (I:=J) (I':=J)
  rw [mfderiv_comp p
      ((contMDiff_subtype_val (I:=J) (n:=∞) (U:=active) (move n k p)).mdifferentiableAt (by simp))
      ((move_smooth n k p).mdifferentiableAt (by simp)),
    mfderiv_comp p (((Deck k).contMDiff p.val).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I:=J) (n:=∞) (U:=active) p).mdifferentiableAt (by simp)),
    GC01.openSubtype_mfderiv_identity,GC01.openSubtype_mfderiv_identity] at hd
  exact hd

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)

theorem point_move (k : ZMod n) (p : active) :
    point x d n S (move n k p)=point x d n S p := by
  change incomingSourcePoint x d n S
      (actualIncomingBoundaryRotation (deckCircle n (k.val : ℤ)) (parameter p).1,(parameter p).2)=_
  unfold incomingSourcePoint incomingPhysicalParameter
  rw [actualIncomingBoundaryRotation_cover n (NeZero.pos n)]
  rfl

set_option maxHeartbeats 20000 in
theorem point_model_derivative (k : ZMod n) (p : active) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (P043ModelDerivative.modelDerivative J (𝓡 4) (point x d n S) (move n k p)).comp
        (mfderiv J J (Deck k) p.val : VT→L[ℝ]VT)=
      P043ModelDerivative.modelDerivative J (𝓡 4) (point x d n S) p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hf : ContMDiff J (𝓡 4) ∞ (point x d n S) := point_smooth x d n S
  have hg : ContMDiff J J ∞ (move n k) := move_smooth n k
  have hT : P043ModelDerivative.modelDerivative J J (move n k) p=
      (mfderiv J J (Deck k) p.val : VT→L[ℝ]VT) :=
    (P043ModelDerivative.eq_mfderiv J J (move n k) p).trans (move_derivative n k p)
  exact P043ModelDerivative.of_contMDiff J (𝓡 4)
    (point x d n S) (move n k) p (mfderiv J J (Deck k) p.val) hf hg hT
    (point_move n x d S k)

set_option maxHeartbeats 30000 in
theorem point_derivative (k : ZMod n) (p : active) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    P043ModelDerivative.modelComp (E:=VT) (F:=Model 4)
        (mfderiv J (𝓡 4) (point x d n S) (move n k p))
        (mfderiv J J (Deck k) p.val)=
      (mfderiv J (𝓡 4) (point x d n S) p : VT→L[ℝ]Model 4) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact P043ModelDerivative.to_mfderiv_fixed J (𝓡 4) (point x d n S) (move n k) p
    (mfderiv J J (Deck k) p.val) (point_model_derivative n x d S k p)

theorem reference_move (tau : capAttachmentTimeOpen x d) (k : ZMod n) (p : active) :
    reference x d tau (move n k p)=
      Geometry.P012IncomingFrame.deck x d n (k.val : ℤ) (reference x d tau p) := rfl

#print axioms point_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingActiveDeck
