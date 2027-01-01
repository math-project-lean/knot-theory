import P043OriginalOutgoingActiveDeck
import P043RotationNativeSigned


/-! The original GG24 canonical frame on every outgoing regular fibre
has the exact finite GG26 law. Dependent physical fibres are compared
through their literal original global frame before taking the inverse. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingSignedGauge
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapEndFrame
open Geometry.GG01 Geometry.GG24 Geometry.GG25Canonical Geometry.GG26CanonicalFibre
open P037OriginalFlat P043OriginalOutgoingCylinderTensor P043OriginalOutgoingActiveDeck
open P039FlatSignedSource
open P026Ordinary
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle)
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor

theorem canonical_rho_eq (D26 : GG26Data x d S hS hAb anchor) (k : ZMod n) (v : V0) :
    Geometry.GG26CanonicalFibre.rho S hS hAb anchor k v=
      signedTransport x d S hS hAb anchor D26 k v := by
  apply (initialFrame S hS hAb anchor).symm.injective
  exact (rho_readback S hS hAb anchor k v).trans (D26.read k v).symm

def modelFrame (e : ActualPulledEndCover x d S) : V0≃ₗᵢ[ℝ]AdjointModel :=
  (actualCanonicalPhysicalFrame x d S hS hAb anchor e).trans
    (actualOriginalFrame S.bundle e.val.2.val).symm

theorem originalModel_heq (P Q : Complement S.completion) (hp : P=Q)
    (v : Fiber S.bundle P) (w : Fiber S.bundle Q) (hv : HEq v w) :
    (actualOriginalFrame S.bundle P).symm v=(actualOriginalFrame S.bundle Q).symm w := by
  subst Q
  exact congrArg (actualOriginalFrame S.bundle P).symm (eq_of_heq hv)

include hPositive in
theorem modelFrame_iterate (j : ℕ) (e : ActualPulledEndCover x d S) (v : V0) :
    modelFrame x d n S hS hAb anchor
      ((actualOutgoingPositiveDeck x d S.completion n)^[j] e)
        (Geometry.GG26CanonicalFibre.rho S hS hAb anchor (j : ZMod n) v)=
      modelFrame x d n S hS hAb anchor e v := by
  have h := actualFrame_iterate_signedForward x d S hS hAb hPositive anchor
    (P026OriginalContext.originalD20 x d n S anchor) j e v
  exact originalModel_heq x d n S _ _
    (congrArg Subtype.val (pulled_iterate_physical x d n S j e)) _ _ h

theorem modelFrame_inverseColour (p : active x d n) (A : AdjointModel) :
    modelFrame x d n S hS hAb anchor (posting x d n S p)
      (inverseColour x d n S hS hAb anchor p A)=A := by
  change (modelFrame x d n S hS hAb anchor (posting x d n S p))
    ((modelFrame x d n S hS hAb anchor (posting x d n S p)).symm A)=A
  exact LinearIsometryEquiv.apply_symm_apply _ _

include hPositive in
theorem inverseColour_signed (hn : 0<n) (D26 : GG26Data x d S hS hAb anchor)
    (k : ZMod n) (p : active x d n) (A : AdjointModel) :
    inverseColour x d n S hS hAb anchor (move x d n hn k p) A=
      signedTransport x d S hS hAb anchor D26 k
        (inverseColour x d n S hS hAb anchor p A) := by
  apply (modelFrame x d n S hS hAb anchor
    (posting x d n S (move x d n hn k p))).injective
  rw [modelFrame_inverseColour]
  have h := modelFrame_iterate x d n S hS hAb hPositive anchor k.val
    (posting x d n S p) (inverseColour x d n S hS hAb anchor p A)
  have hk : (k.val : ZMod n)=k := by simp
  rw [hk,canonical_rho_eq x d n S hS hAb anchor D26,
    ←posting_move x d n hn S k p,modelFrame_inverseColour] at h
  exact h.symm

#print axioms modelFrame_iterate
#print axioms inverseColour_signed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingSignedGauge
