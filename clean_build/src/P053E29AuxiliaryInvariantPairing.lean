import P053E29AuxiliaryNativeForms
import P053SignedGlobalPairing
import P053AuxiliaryGlobalDeck
import P037AuxiliaryDeckMetric
import P037CylinderDeckMetric

/-! Actual original signed full-jet pairing invariance on all four
auxiliary carriers. Every metric law below is the already constructed
same-B original P037 law, not an additional invariance premise. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
set_option maxErrors 1
open Set Function Filter Manifold
open scoped ContDiff Topology BigOperators Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
open Geometry Geometry.GG26CanonicalFibre Geometry.GG26 Geometry.GG17
open GG41Original GG41Product P037OriginalFlat P037ActualNative
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary P037IncomingAuxiliary
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingPhysicalMeasure001
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open NativeFiniteJets NativeTargetJets NativeSobolevCompletion NativeEuclideanL2

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor) (hn : 0 < n)
  (G : GG41OriginalSelection x d n S hn anchor) (part : AuxiliaryComponent)

theorem nativePairingField_globalDeck_outgoingCap (q m : ℕ)
    (a b : Core x d S hS hAb anchor D26 hn G .outgoingCap q)
    (k : ZMod n) (p : Carrier x d hn .outgoingCap) :
    nativePairingField x d S hS hAb anchor D26 hn G .outgoingCap q m a b
      (auxiliaryGlobalDeck x d S hS anchor hn G .outgoingCap k p) =
    nativePairingField x d S hS hAb anchor D26 hn G .outgoingCap q m a b p := by
  letI : T2Space (Carrier x d hn .outgoingCap) := capT2 x d hn .outgoingCap
  letI : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) := outgoingNativeAuxiliary_hausdorff x d n hn
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor G
  exact physicalScalarPairing_globalDeck x d S hS hAb anchor D26 (𝓡 4)
    (outgoingMatchedCharts x d S hS anchor hn G)
    (P037OutgoingAtlas.charts_cover x d n hn S anchor G)
    (outgoingCapFiniteDiffeomorph x d S hS anchor hn G)
    (P037OutgoingMetric.nativeMetric x d n hn S anchor G hS)
    (P037AuxiliaryDeckMetric.outgoing_global_chart x d n hn S anchor G hS)
    q m a b (Nat.factorial q : ℝ)⁻¹
    (nativePairingField x d S hS hAb anchor D26 hn G .outgoingCap q m a b)
    (by
      intro i z hz
      have h := nativePairingField_read x d S hS hAb anchor D26 hn G .outgoingCap q m a b i z hz
      dsimp only [nativePhysicalPairing, connection, P037OriginalFlat.flatCoefficients,
        P053.SignedGlobalJets.connection, orderedReadout, physicalOrderedReadout,
        atlas, metric, auxiliaryRawAtlas, auxiliaryRawMetric, ordered, alternating,
        physicalSubmodule, outgoingCapPhysicalCore, P037OutgoingAtlas.nativeAtlas, outgoingMatchedCharts] at h ⊢
      exact h)
    k p

theorem nativePairingField_globalDeck_incomingCap (q m : ℕ)
    (a b : Core x d S hS hAb anchor D26 hn G .incomingCap q)
    (k : ZMod n) (p : Carrier x d hn .incomingCap) :
    nativePairingField x d S hS hAb anchor D26 hn G .incomingCap q m a b
      (auxiliaryGlobalDeck x d S hS anchor hn G .incomingCap k p) =
    nativePairingField x d S hS hAb anchor D26 hn G .incomingCap q m a b p := by
  letI : T2Space (Carrier x d hn .incomingCap) := capT2 x d hn .incomingCap
  letI : T2Space (ActualIncomingNativeCap x d) := P037IncomingGeometry.actualIncoming_t2Space x d
  letI := P037IncomingShort.chartedSpace x d G.gamma G.gamma_pos G.gamma_lt_width.le
  exact physicalScalarPairing_globalDeck x d S hS hAb anchor D26 (𝓡 4)
    (incomingMatchedCharts x d S anchor hn G)
    (P037IncomingShort.charts_cover x d G.gamma G.gamma_pos G.gamma_lt_width.le)
    (P037IncomingGeometry.shortFiniteDiffeomorph x d G.gamma G.gamma_pos G.gamma_lt_width.le n)
    (P037IncomingMetric.nativeMetric x d n hn S anchor G hS)
    (P037AuxiliaryDeckMetric.incoming_global_chart x d n hn S anchor G hS)
    q m a b (Nat.factorial q : ℝ)⁻¹
    (nativePairingField x d S hS hAb anchor D26 hn G .incomingCap q m a b)
    (by
      intro i z hz
      have h := nativePairingField_read x d S hS hAb anchor D26 hn G .incomingCap q m a b i z hz
      dsimp only [nativePhysicalPairing, connection, P037OriginalFlat.flatCoefficients,
        P053.SignedGlobalJets.connection, orderedReadout, physicalOrderedReadout,
        atlas, metric, auxiliaryRawAtlas, auxiliaryRawMetric, ordered, alternating,
        physicalSubmodule, incomingCapPhysicalCore, P037IncomingShort.nativeAtlas, incomingMatchedCharts] at h ⊢
      exact h)
    k p

theorem nativePairingField_globalDeck_outgoingCylinder (q m : ℕ)
    (a b : Core x d S hS hAb anchor D26 hn G .outgoingCylinder q)
    (k : ZMod n) (p : Carrier x d hn .outgoingCylinder) :
    nativePairingField x d S hS hAb anchor D26 hn G .outgoingCylinder q m a b
      (auxiliaryGlobalDeck x d S hS anchor hn G .outgoingCylinder k p) =
    nativePairingField x d S hS hAb anchor D26 hn G .outgoingCylinder q m a b p := by
  letI : T2Space (Carrier x d hn .outgoingCylinder) := capT2 x d hn .outgoingCylinder
  letI : T2Space (SourceCapBranchedCarrier.CapFilledCarrier x d n) := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI := outgoingBoundaryChartedSpace x d n hn
  exact physicalScalarPairing_globalDeck x d S hS hAb anchor D26 OutgoingNativeProductModel
    (outgoingCylinderChartE4 x d n hn) (outgoingCylinderCharts_cover x d hn)
    (outgoingCylinderFiniteDiffeomorph x d n hn)
    (P037CylinderMetric.outgoingCylinder x d n hn S anchor G)
    (P037CylinderDeckMetric.outgoing_global_chart x d n hn S anchor G)
    q m a b (Nat.factorial q : ℝ)⁻¹
    (nativePairingField x d S hS hAb anchor D26 hn G .outgoingCylinder q m a b)
    (by
      intro i z hz
      have h := nativePairingField_read x d S hS hAb anchor D26 hn G .outgoingCylinder q m a b i z hz
      dsimp only [nativePhysicalPairing, connection, P037OriginalFlat.flatCoefficients,
        P053.SignedGlobalJets.connection, orderedReadout, physicalOrderedReadout,
        atlas, metric, auxiliaryRawAtlas, auxiliaryRawMetric, ordered, alternating,
        physicalSubmodule, outgoingCylinderPhysicalCore, outgoingCylinderNativeAtlas] at h ⊢
      exact h)
    k p

theorem nativePairingField_globalDeck_incomingCylinder (q m : ℕ)
    (a b : Core x d S hS hAb anchor D26 hn G .incomingCylinder q)
    (k : ZMod n) (p : Carrier x d hn .incomingCylinder) :
    nativePairingField x d S hS hAb anchor D26 hn G .incomingCylinder q m a b
      (auxiliaryGlobalDeck x d S hS anchor hn G .incomingCylinder k p) =
    nativePairingField x d S hS hAb anchor D26 hn G .incomingCylinder q m a b p := by
  letI : T2Space (Carrier x d hn .incomingCylinder) := capT2 x d hn .incomingCylinder
  exact physicalScalarPairing_globalDeck x d S hS hAb anchor D26 SphereTimeModel
    incomingCylinderChartE4 incomingCylinderCharts_cover (incomingCylinderFiniteDiffeomorph n)
    (P037CylinderMetric.incomingCylinder x d n hn S hS)
    (P037CylinderDeckMetric.incoming_global_chart x d n hn S hS)
    q m a b (Nat.factorial q : ℝ)⁻¹
    (nativePairingField x d S hS hAb anchor D26 hn G .incomingCylinder q m a b)
    (by
      intro i z hz
      have h := nativePairingField_read x d S hS hAb anchor D26 hn G .incomingCylinder q m a b i z hz
      dsimp only [nativePhysicalPairing, connection, P037OriginalFlat.flatCoefficients,
        P053.SignedGlobalJets.connection, orderedReadout, physicalOrderedReadout,
        atlas, metric, auxiliaryRawAtlas, auxiliaryRawMetric, ordered, alternating,
        physicalSubmodule, incomingCylinderPhysicalCore, incomingCylinderNativeAtlas] at h ⊢
      exact h)
    k p

theorem nativePairingField_globalDeck (q m : ℕ)
    (a b : Core x d S hS hAb anchor D26 hn G part q)
    (k : ZMod n) (p : Carrier x d hn part) :
    nativePairingField x d S hS hAb anchor D26 hn G part q m a b
      (auxiliaryGlobalDeck x d S hS anchor hn G part k p) =
    nativePairingField x d S hS hAb anchor D26 hn G part q m a b p := by
  letI : T2Space (Carrier x d hn part) := capT2 x d hn part
  cases part with
  | outgoingCap => exact nativePairingField_globalDeck_outgoingCap x d S hS hAb anchor D26 hn G q m a b k p
  | incomingCap => exact nativePairingField_globalDeck_incomingCap x d S hS hAb anchor D26 hn G q m a b k p
  | outgoingCylinder => exact nativePairingField_globalDeck_outgoingCylinder x d S hS hAb anchor D26 hn G q m a b k p
  | incomingCylinder => exact nativePairingField_globalDeck_incomingCylinder x d S hS hAb anchor D26 hn G q m a b k p

#print axioms nativePairingField_globalDeck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
