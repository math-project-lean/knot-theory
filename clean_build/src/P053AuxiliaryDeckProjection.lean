import P053AuxiliaryDeckValues

/-! The original global deck fixes the actual physical projection. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 100000
open Function
open scoped Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
open Geometry Geometry.GG41Original P037OriginalFlat P037ActualNative
open GG40OutgoingAuxiliary GG39bActualDeck
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n] (hS : S.GeometryConditions)
  (anchor : Circle) (hn : 0 < n) (G : GG41OriginalSelection x d n S hn anchor)

theorem projection_nativeFiniteDeck {M N : Type*}
    [TopologicalSpace M] (P : M → N) (f : M ≃ₜ M)
    (hP : Semiconj P (f : M → M) id) {r : ℕ} (k : ZMod r) (p : M) :
    P (nativeFiniteDeck f k p) = P p := by
  have hi : P ((f : M → M)^[k.val] p) = P p := by
    simpa using hP.iterate_right k.val p
  exact (congrArg P (nativeIterateHomeomorph_apply f k.val p)).trans hi

theorem incomingCylinder_projection_positive (r : ℕ) (hr : 0 < r)
    (q : IncomingCylinder) :
    Prod.map (incomingNativeSphereMap r) (id : ℝ → ℝ) (incomingCylinderPositive r q) =
      Prod.map (incomingNativeSphereMap r) (id : ℝ → ℝ) q := by
  exact congrArg (fun y : IncomingBoundary => (y,q.2)) (incomingPositive_projection r hr q.1)

theorem incomingCylinder_projection_finite (r : ℕ) (hr : 0 < r)
    (k : ZMod r) (p : IncomingCylinder) :
    Prod.map (incomingNativeSphereMap r) (id : ℝ → ℝ) (nativeFiniteDeck (incomingCylinderPositive r) k p) =
      Prod.map (incomingNativeSphereMap r) (id : ℝ → ℝ) p :=
  projection_nativeFiniteDeck (Prod.map (incomingNativeSphereMap r) (id : ℝ → ℝ))
    (incomingCylinderPositive r) (incomingCylinder_projection_positive r hr) k p

theorem physicalProjection_outgoingCap_globalDeck (k : ZMod n)
    (p : Carrier x d hn .outgoingCap) :
    physicalProjection x d hn .outgoingCap (auxiliaryGlobalDeck x d S hS anchor hn G .outgoingCap k p) =
      physicalProjection x d hn .outgoingCap p := by
  exact (congrArg (outgoingNativeToPhysical x d n hn)
    (auxiliaryGlobalDeck_outgoingCap x d S hS anchor hn G k p)).trans
      (projection_nativeFiniteDeck (outgoingNativeToPhysical x d n hn)
        (outgoingActualPositiveDeckHomeomorph x d n hn)
        (outgoingNativeToPhysical_positiveDeck x d n hn) k p)

theorem physicalProjection_incomingCap_globalDeck (k : ZMod n)
    (p : Carrier x d hn .incomingCap) :
    physicalProjection x d hn .incomingCap (auxiliaryGlobalDeck x d S hS anchor hn G .incomingCap k p) =
      physicalProjection x d hn .incomingCap p := by
  exact (congrArg (P037IncomingGeometry.physicalProjection x d n)
    (auxiliaryGlobalDeck_incomingCap x d S hS anchor hn G k p)).trans
      (P037IncomingGeometry.physicalProjection_finiteDeck x d k p)

theorem physicalProjection_outgoingCylinder_globalDeck (k : ZMod n)
    (p : Carrier x d hn .outgoingCylinder) :
    physicalProjection x d hn .outgoingCylinder (auxiliaryGlobalDeck x d S hS anchor hn G .outgoingCylinder k p) =
      physicalProjection x d hn .outgoingCylinder p := by
  let P := Prod.map (Geometry.GG41OutgoingPhysicalMeasure.outgoingBoundaryPhysicalProjection x d n)
    (id : ℝ → ℝ)
  have he : Semiconj P (outgoingCylinderPositive x d n hn) id := fun _ => rfl
  exact (congrArg P (auxiliaryGlobalDeck_outgoingCylinder x d S hS anchor hn G k p)).trans
    (projection_nativeFiniteDeck P (outgoingCylinderPositive x d n hn) he k p)

theorem physicalProjection_incomingCylinder_globalDeck (k : ZMod n)
    (p : Carrier x d hn .incomingCylinder) :
    physicalProjection x d hn .incomingCylinder (auxiliaryGlobalDeck x d S hS anchor hn G .incomingCylinder k p) =
      physicalProjection x d hn .incomingCylinder p := by
  exact (congrArg (Prod.map (incomingNativeSphereMap n) (id : ℝ → ℝ))
    (auxiliaryGlobalDeck_incomingCylinder x d S hS anchor hn G k p)).trans
      (incomingCylinder_projection_finite n hn k p)


theorem physicalProjection_globalDeck (part : AuxiliaryComponent) (k : ZMod n)
    (p : Carrier x d hn part) :
    physicalProjection x d hn part (auxiliaryGlobalDeck x d S hS anchor hn G part k p) =
      physicalProjection x d hn part p := by
  cases part with
  | outgoingCap => exact physicalProjection_outgoingCap_globalDeck x d S hS anchor hn G k p
  | incomingCap => exact physicalProjection_incomingCap_globalDeck x d S hS anchor hn G k p
  | outgoingCylinder => exact physicalProjection_outgoingCylinder_globalDeck x d S hS anchor hn G k p
  | incomingCylinder => exact physicalProjection_incomingCylinder_globalDeck x d S hS anchor hn G k p

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap.physicalProjection_globalDeck
