import P053ProductLocalTensorEnergy

/-! The original product connection has the same coefficient germs at every
time translate. The fixed-profile energy constants therefore work for
every translated chart and every smooth tensor on its actual open domain. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053ProductTranslatedTensorEnergy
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

theorem incoming_pairing_translate (ia : IncomingChartIndex × Bool) (a b : ℝ) (q m : ℕ)
    (f g : NativeE 4 → NativeOrdered 4 q F) (z : NativeE 4)
    (hz : z ∈ (inA).domain ((ia.1,a),ia.2)) (e : Fin 4 → NativeE 4) :
    _root_.P053.CrossAtlasTensorNaturality.finitePairing
      ((inConn).christoffel ((ia.1,a),ia.2)) ((inConn).coefficient ((ia.1,a),ia.2)) f g m z e =
    _root_.P053.CrossAtlasTensorNaturality.finitePairing
      ((inConn).christoffel ((ia.1,b),ia.2)) ((inConn).coefficient ((ia.1,b),ia.2)) f g m z e := by
  exact _root_.P053.CrossAtlasTensorNaturality.finite_pairing_congr_on
    ((inConn).christoffel ((ia.1,a),ia.2)) ((inConn).coefficient ((ia.1,a),ia.2))
    ((inConn).christoffel ((ia.1,b),ia.2)) ((inConn).coefficient ((ia.1,b),ia.2))
    ((inA).domain ((ia.1,a),ia.2)) ((inA).domain_open ((ia.1,a),ia.2))
    (fun y hy => incoming_LC_translate x d n hn S hS ia.1 a b ia.2 y hy) (fun _ _ => rfl)
    f g f g (fun _ _ => rfl) (fun _ _ => rfl) m z hz e

theorem incoming (ia : IncomingChartIndex × Bool) (q m rank : ℕ)
    (Q : Set (NativeE 4)) (hQ : IsCompact Q) (hQU : Q ⊆ (inA).domain ((ia.1,0),ia.2))
    (L : NativeOrdered 4 q F ≃L[ℝ] NativeE rank) :
    ∃ Fwd Rev : ℝ, 0 < Fwd ∧ 0 < Rev ∧
      ∀ (a : ℝ) (U : Set (NativeE 4)), IsOpen U →
        U ⊆ (inA).domain ((ia.1,a),ia.2) → Q ⊆ U →
        ∀ f : NativeE 4 → NativeOrdered 4 q F,
          ContDiffOn ℝ ∞ f U → ∀ z ∈ Q,
            P038.FlatJetEnergy.energy 4 rank m (L ∘ f) z ≤
              Fwd * _root_.P053.CrossAtlasTensorNaturality.finitePairing
                ((inConn).christoffel ((ia.1,a),ia.2)) ((inConn).coefficient ((ia.1,a),ia.2))
                f f m z (Geometry.GG37.nativeMetricFrame inA inG ((ia.1,0),ia.2) z) ∧
            _root_.P053.CrossAtlasTensorNaturality.finitePairing
                ((inConn).christoffel ((ia.1,a),ia.2)) ((inConn).coefficient ((ia.1,a),ia.2))
                f f m z (Geometry.GG37.nativeMetricFrame inA inG ((ia.1,0),ia.2) z) ≤
              Rev * P038.FlatJetEnergy.energy 4 rank m (L ∘ f) z := by
  obtain ⟨Fwd,Rev,hFwd,hRev,hbound⟩ :=
    P053ProductLocalTensorEnergy.incoming x d n hn S hS hAb anchor ia q m rank Q hQ hQU L
  refine ⟨Fwd,Rev,hFwd,hRev,?_⟩
  intro a U hU hUi hQU' f hf z hz
  have hUi0 : U ⊆ (inA).domain ((ia.1,0),ia.2) := by
    rw [← incoming_domain_translate ia.1 a 0 ia.2]
    exact hUi
  have hpair := incoming_pairing_translate x d n hn S hS hAb anchor ia a 0 q m f f z (hUi (hQU' hz))
    (Geometry.GG37.nativeMetricFrame inA inG ((ia.1,0),ia.2) z)
  rw [hpair]
  exact hbound U hU hUi0 hQU' f hf z hz

variable (D : GG41OriginalSelection x d n S hn anchor)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "outA" => P037ProductOriented.outgoingCylinderAtlas x d n hn
local notation "outG" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor D
local notation "outConn" => outgoingConnection x d n hn S hS hAb anchor D

theorem outgoing_pairing_translate (ia : OutgoingChartIndex x d n hn × Bool) (a b : ℝ) (q m : ℕ)
    (f g : NativeE 4 → NativeOrdered 4 q F) (z : NativeE 4)
    (hz : z ∈ (outA).domain ((ia.1,a),ia.2)) (e : Fin 4 → NativeE 4) :
    _root_.P053.CrossAtlasTensorNaturality.finitePairing
      ((outConn).christoffel ((ia.1,a),ia.2)) ((outConn).coefficient ((ia.1,a),ia.2)) f g m z e =
    _root_.P053.CrossAtlasTensorNaturality.finitePairing
      ((outConn).christoffel ((ia.1,b),ia.2)) ((outConn).coefficient ((ia.1,b),ia.2)) f g m z e := by
  exact _root_.P053.CrossAtlasTensorNaturality.finite_pairing_congr_on
    ((outConn).christoffel ((ia.1,a),ia.2)) ((outConn).coefficient ((ia.1,a),ia.2))
    ((outConn).christoffel ((ia.1,b),ia.2)) ((outConn).coefficient ((ia.1,b),ia.2))
    ((outA).domain ((ia.1,a),ia.2)) ((outA).domain_open ((ia.1,a),ia.2))
    (fun y hy => outgoing_LC_translate x d n hn S anchor D ia.1 a b ia.2 y hy) (fun _ _ => rfl)
    f g f g (fun _ _ => rfl) (fun _ _ => rfl) m z hz e

theorem outgoing (ia : OutgoingChartIndex x d n hn × Bool) (q m rank : ℕ)
    (Q : Set (NativeE 4)) (hQ : IsCompact Q) (hQU : Q ⊆ (outA).domain ((ia.1,0),ia.2))
    (L : NativeOrdered 4 q F ≃L[ℝ] NativeE rank) :
    ∃ Fwd Rev : ℝ, 0 < Fwd ∧ 0 < Rev ∧
      ∀ (a : ℝ) (U : Set (NativeE 4)), IsOpen U →
        U ⊆ (outA).domain ((ia.1,a),ia.2) → Q ⊆ U →
        ∀ f : NativeE 4 → NativeOrdered 4 q F,
          ContDiffOn ℝ ∞ f U → ∀ z ∈ Q,
            P038.FlatJetEnergy.energy 4 rank m (L ∘ f) z ≤
              Fwd * _root_.P053.CrossAtlasTensorNaturality.finitePairing
                ((outConn).christoffel ((ia.1,a),ia.2)) ((outConn).coefficient ((ia.1,a),ia.2))
                f f m z (Geometry.GG37.nativeMetricFrame outA outG ((ia.1,0),ia.2) z) ∧
            _root_.P053.CrossAtlasTensorNaturality.finitePairing
                ((outConn).christoffel ((ia.1,a),ia.2)) ((outConn).coefficient ((ia.1,a),ia.2))
                f f m z (Geometry.GG37.nativeMetricFrame outA outG ((ia.1,0),ia.2) z) ≤
              Rev * P038.FlatJetEnergy.energy 4 rank m (L ∘ f) z := by
  obtain ⟨Fwd,Rev,hFwd,hRev,hbound⟩ :=
    P053ProductLocalTensorEnergy.outgoing x d n hn S hS hAb anchor D ia q m rank Q hQ hQU L
  refine ⟨Fwd,Rev,hFwd,hRev,?_⟩
  intro a U hU hUi hQU' f hf z hz
  have hUi0 : U ⊆ (outA).domain ((ia.1,0),ia.2) := by
    rw [← outgoing_domain_translate x d n hn ia.1 a 0 ia.2]
    exact hUi
  have hpair := outgoing_pairing_translate x d n hn S hS hAb anchor D ia a 0 q m f f z (hUi (hQU' hz))
    (Geometry.GG37.nativeMetricFrame outA outG ((ia.1,0),ia.2) z)
  rw [hpair]
  exact hbound U hU hUi0 hQU' f hf z hz

#print axioms incoming_pairing_translate
#print axioms outgoing_pairing_translate
#print axioms incoming
#print axioms outgoing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053ProductTranslatedTensorEnergy
