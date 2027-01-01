import P043OriginalIncomingCylinderTensor
import P043RotationNativeSigned
import P043GlobalIncomingInverseOperator

/-! The actual incoming P012 gauge has exactly the GG26 finite signed
coefficient law.  The integer deck is the canonical representative of
the same finite action; no independent sign or fibre action is chosen. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingSignedGauge
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapAdjointParallelGauge
open Geometry.GG26CanonicalFibre Geometry.P012IncomingFrame
open P037OriginalFlat
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ} [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

theorem inverse_frame (p : IncomingPuncturedCollarParameters x d) (A : AdjointModel) :
    inverseOperator x d S hS anchor hR hAb p
      (frameOperator x d S hS anchor hR hAb p A)=A :=
  P043GlobalIncomingInverseOperator.inverse_frame x d S hS anchor hR hAb p A

theorem frame_inverse (p : IncomingPuncturedCollarParameters x d) (A : AdjointModel) :
    frameOperator x d S hS anchor hR hAb p
      (inverseOperator x d S hS anchor hR hAb p A)=A :=
  P043GlobalIncomingInverseOperator.frame_inverse x d S hS anchor hR hAb p A

variable (pos : PositiveNormalConvention S)

include pos in
theorem inverse_integer_signed (p : IncomingPuncturedCollarParameters x d)
    (s : Completion.Surface d.disk) (k : ℤ) (A : AdjointModel) :
    inverseOperator x d S hS anchor hR hAb (deck x d n k p) A=
      (S.atlas.charts s).isotropy k
        (inverseOperator x d S hS anchor hR hAb p A) := by
  have he := frameOperator_signed_deck x d S hS anchor hR hAb pos s k p
    (inverseOperator x d S hS anchor hR hAb p A)
  rw [frame_inverse] at he
  have h := congrArg (inverseOperator x d S hS anchor hR hAb (deck x d n k p)) he
  rw [inverse_frame] at h
  exact h.symm

variable (D26 : GG26Data x d S hS hAb anchor)

include pos in
theorem inverse_finite_signed (p : IncomingPuncturedCollarParameters x d)
    (k : ZMod n) (A : AdjointModel) :
    initialFrame S hS hAb anchor
      (inverseOperator x d S hS anchor hR hAb (deck x d n (k.val : ℤ) p) A)=
    signedTransport x d S hS hAb anchor D26 k
      (initialFrame S hS hAb anchor (inverseOperator x d S hS anchor hR hAb p A)) := by
  apply (initialFrame S hS hAb anchor).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  have hr := D26.read k
    (initialFrame S hS hAb anchor (inverseOperator x d S hS anchor hR hAb p A))
  change (initialFrame S hS hAb anchor).symm
    (signedTransport x d S hS hAb anchor D26 k
      (initialFrame S hS hAb anchor (inverseOperator x d S hS anchor hR hAb p A)))=
    Geometry.GG26.originalFiniteIsometry S.bundle
      (S.atlas.charts (Geometry.GG21PositiveAxisPoint.positiveAxisSurface (d:=d.disk) anchor)) k
      ((initialFrame S hS hAb anchor).symm
        (initialFrame S hS hAb anchor (inverseOperator x d S hS anchor hR hAb p A))) at hr
  rw [hr,LinearIsometryEquiv.symm_apply_apply]
  have hk : ((k.val : ℤ) : ZMod n)=k := by simp
  have hi := Geometry.GG26.originalFiniteIsometry_intCast S.bundle
    (S.atlas.charts (Geometry.GG21PositiveAxisPoint.positiveAxisSurface (d:=d.disk) anchor)) (k.val : ℤ)
  rw [hk] at hi
  rw [hi]
  exact inverse_integer_signed x d S hS hAb anchor hR pos p _ (k.val : ℤ) A

#print axioms inverse_finite_signed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingSignedGauge
