import P053FlatLocalTensorEnergy
import P053E28ProductFrames

/-! Actual original incoming and outgoing product geometry supplies both
finite-order local tensor energy comparisons, on any open neighborhood of
the prescribed compact profile. All compact extensions are constructed. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053ProductLocalTensorEnergy
open P037NativeAtlas P037OriginalFlat P037OrientedGeometry P037ProductOriented P037ActualNative
open P053E28ProductFrames NativeFiniteJets
open Geometry Geometry.GG41Original Geometry.GG41Product
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
local notation "F" => InitialFibre x d S hS hAb anchor
local notation "inA" => P037ProductOriented.incomingCylinderAtlas
local notation "inG" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "inConn" => incomingConnection x d n hn S hS hAb anchor

theorem incoming (ia : IncomingChartIndex × Bool) (q m rank : ℕ)
    (Q : Set (NativeE 4)) (hQ : IsCompact Q) (hQU : Q ⊆ (inA).domain ((ia.1,0),ia.2))
    (L : NativeOrdered 4 q F ≃L[ℝ] NativeE rank) :
    ∃ Fwd Rev : ℝ, 0 < Fwd ∧ 0 < Rev ∧
      ∀ (U : Set (NativeE 4)), IsOpen U → U ⊆ (inA).domain ((ia.1,0),ia.2) → Q ⊆ U →
        ∀ f : NativeE 4 → NativeOrdered 4 q F,
          ContDiffOn ℝ ∞ f U → ∀ z ∈ Q,
            P038.FlatJetEnergy.energy 4 rank m (L ∘ f) z ≤
              Fwd * _root_.P053.CrossAtlasTensorNaturality.finitePairing
                ((inConn).christoffel ((ia.1,0),ia.2)) ((inConn).coefficient ((ia.1,0),ia.2))
                f f m z (Geometry.GG37.nativeMetricFrame inA inG ((ia.1,0),ia.2) z) ∧
            _root_.P053.CrossAtlasTensorNaturality.finitePairing
                ((inConn).christoffel ((ia.1,0),ia.2)) ((inConn).coefficient ((ia.1,0),ia.2))
                f f m z (Geometry.GG37.nativeMetricFrame inA inG ((ia.1,0),ia.2) z) ≤
              Rev * P038.FlatJetEnergy.energy 4 rank m (L ∘ f) z := by
  exact P053FlatLocalTensorEnergy.compact_open_two_sided x d S hS hAb anchor SphereTimeModel
    (charts SphereTimeModel incomingCylinderChartE4 P037ProductCalibration.incomingCylinderData)
    (charts_cover SphereTimeModel incomingCylinderChartE4 P037ProductCalibration.incomingCylinderData
      incomingCylinderCharts_cover)
    incomingCylinderLaws inConn (fun _ => contDiffOn_const)
    (P026LC.nativeLC_smooth inA inG) inG ((ia.1,0),ia.2) q m rank Q hQ hQU L

variable (D : GG41OriginalSelection x d n S hn anchor)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "outA" => P037ProductOriented.outgoingCylinderAtlas x d n hn
local notation "outG" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor D
local notation "outConn" => outgoingConnection x d n hn S hS hAb anchor D

theorem outgoing (ia : OutgoingChartIndex x d n hn × Bool) (q m rank : ℕ)
    (Q : Set (NativeE 4)) (hQ : IsCompact Q) (hQU : Q ⊆ (outA).domain ((ia.1,0),ia.2))
    (L : NativeOrdered 4 q F ≃L[ℝ] NativeE rank) :
    ∃ Fwd Rev : ℝ, 0 < Fwd ∧ 0 < Rev ∧
      ∀ (U : Set (NativeE 4)), IsOpen U → U ⊆ (outA).domain ((ia.1,0),ia.2) → Q ⊆ U →
        ∀ f : NativeE 4 → NativeOrdered 4 q F,
          ContDiffOn ℝ ∞ f U → ∀ z ∈ Q,
            P038.FlatJetEnergy.energy 4 rank m (L ∘ f) z ≤
              Fwd * _root_.P053.CrossAtlasTensorNaturality.finitePairing
                ((outConn).christoffel ((ia.1,0),ia.2)) ((outConn).coefficient ((ia.1,0),ia.2))
                f f m z (Geometry.GG37.nativeMetricFrame outA outG ((ia.1,0),ia.2) z) ∧
            _root_.P053.CrossAtlasTensorNaturality.finitePairing
                ((outConn).christoffel ((ia.1,0),ia.2)) ((outConn).coefficient ((ia.1,0),ia.2))
                f f m z (Geometry.GG37.nativeMetricFrame outA outG ((ia.1,0),ia.2) z) ≤
              Rev * P038.FlatJetEnergy.energy 4 rank m (L ∘ f) z := by
  exact P053FlatLocalTensorEnergy.compact_open_two_sided x d S hS hAb anchor OutgoingNativeProductModel
    (charts OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
      (P037ProductCalibration.outgoingCylinderData x d n hn))
    (charts_cover OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
      (P037ProductCalibration.outgoingCylinderData x d n hn) (outgoingCylinderCharts_cover x d hn))
    (outgoingCylinderLaws x d n hn) outConn (fun _ => contDiffOn_const)
    (P026LC.nativeLC_smooth outA outG) outG ((ia.1,0),ia.2) q m rank Q hQ hQU L

#print axioms incoming
#print axioms outgoing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053ProductLocalTensorEnergy
