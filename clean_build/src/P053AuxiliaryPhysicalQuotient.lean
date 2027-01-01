import P053AuxiliaryDeckValues
import P053OutgoingDeckFibres
import P053AuxiliaryProperProjection

/-! Exact four-component binding of proved quotient topology and full
physical fibres to the E29 original auxiliary carriers and global deck. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
open Function Topology
open scoped Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
open Geometry Geometry.GG41Original P037OriginalFlat P037ActualNative
open GG40OutgoingAuxiliary P037IncomingAuxiliary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply

universe u
section TopologyBindings
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ} [NeZero n]
  (hn : 0 < n)

scoped instance physicalT2 (part : AuxiliaryComponent) :
    T2Space (PhysicalCarrier x d part) := by
  cases part with
  | outgoingCap => exact outgoingAuxiliary_hausdorff x d
  | incomingCap => exact P037IncomingGeometry.actualIncoming_t2Space x d
  | outgoingCylinder => change T2Space (UnitS3 × ℝ); infer_instance
  | incomingCylinder => change T2Space (UnitS3 × ℝ); infer_instance

theorem physicalProjection_quotient (part : AuxiliaryComponent) :
    IsQuotientMap (physicalProjection x d hn part) := by
  cases part with
  | outgoingCap => exact P053AuxiliaryQuotient.outgoingCap_quotient x d n hn
  | incomingCap => exact P053AuxiliaryQuotient.incomingCap_quotient x d n hn
  | outgoingCylinder => exact P053AuxiliaryQuotient.outgoingCylinder_quotient x d n hn
  | incomingCylinder => exact P053AuxiliaryQuotient.incomingCylinder_quotient n hn

end TopologyBindings

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n] (hS : S.GeometryConditions)
  (anchor : Circle) (hn : 0 < n) (G : GG41OriginalSelection x d n S hn anchor)

theorem physicalProjection_fibre (part : AuxiliaryComponent)
    (a b : Carrier x d hn part)
    (h : physicalProjection x d hn part a = physicalProjection x d hn part b) :
    ∃ k : ZMod n, auxiliaryGlobalDeck x d S hS anchor hn G part k a = b := by
  cases part with
  | outgoingCap =>
      obtain ⟨k,hk⟩ := P053AuxiliaryQuotient.outgoingCap_fibre x d n hn a b h
      exact ⟨k,(auxiliaryGlobalDeck_outgoingCap x d S hS anchor hn G k a).trans
        ((nativeIterateHomeomorph_apply (outgoingActualPositiveDeckHomeomorph x d n hn) k.val a).trans hk)⟩
  | incomingCap =>
      obtain ⟨k,hk⟩ := P053AuxiliaryQuotient.incomingCap_fibre x d n a b h
      exact ⟨k,(auxiliaryGlobalDeck_incomingCap x d S hS anchor hn G k a).trans hk⟩
  | outgoingCylinder =>
      obtain ⟨k,hk⟩ := P053AuxiliaryQuotient.outgoingCylinder_fibre x d n hn a b h
      exact ⟨k,(auxiliaryGlobalDeck_outgoingCylinder x d S hS anchor hn G k a).trans hk⟩
  | incomingCylinder =>
      obtain ⟨k,hk⟩ := P053AuxiliaryQuotient.incomingCylinder_fibre n a b h
      exact ⟨k,(auxiliaryGlobalDeck_incomingCylinder x d S hS anchor hn G k a).trans hk⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap.physicalProjection_quotient
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap.physicalProjection_fibre
