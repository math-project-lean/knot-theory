import P053E29AuxiliaryGeometry

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option maxErrors 1
open Set Function MeasureTheory Filter Manifold
open scoped ContDiff Topology BigOperators Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
open Geometry Geometry.GG26CanonicalFibre Geometry.GG26 Geometry.GG17
open GG41Original GG41Product P037OriginalFlat P037ActualNative
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary P037IncomingAuxiliary
open Geometry.GG41IncomingMeasure Geometry.GG41IncomingPhysicalMeasure
open Geometry.GG41OutgoingPhysicalMeasure
open Geometry.GG41CollarMeasure
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingPhysicalMeasure001
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open NativeFiniteJets NativeTargetJets NativeSobolevCompletion NativeEuclideanL2
open P038.LocalizedCompletion P053.RellichNativeFinite


universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor) (hn : 0 < n)
  (G : GG41OriginalSelection x d n S hn anchor)

variable (part : AuxiliaryComponent)
local notation "A" => atlas x d S hS anchor hn G part
local notation "V" => fibres x d S hS hAb anchor hn G part
local notation "B" => adjoint x d S hS hAb anchor hn G part
local notation "g" => metric x d S hS anchor hn G part

def WeightCoreReadback (q : ℕ) (weight : Carrier x d hn part → ℝ)
    (weightCore : Core x d S hS hAb anchor D26 hn G part q →ₗ[ℝ]
      Core x d S hS hAb anchor D26 hn G part q) : Prop :=
  ∀ (a : Core x d S hS hAb anchor D26 hn G part q) (i : (A).Chart) (z : (A).Model),
    (weightCore a).val.val i z = weight ((A).projection i z) • a.val.val i z

def PhysicalPairingReadback (q : ℕ)
    (weightCore : Core x d S hS hAb anchor D26 hn G part q →ₗ[ℝ]
      Core x d S hS hAb anchor D26 hn G part q)
    (physicalPairing : ℕ → Core x d S hS hAb anchor D26 hn G part q →
      Core x d S hS hAb anchor D26 hn G part q → PhysicalCarrier x d part → ℝ) : Prop :=
  ∀ (m : ℕ) (a b : Core x d S hS hAb anchor D26 hn G part q)
      (i : (A).Chart) (z : (A).Model), z ∈ (A).domain i →
    physicalPairing m a b
      (physicalProjection x d hn part ((A).projection i z)) =
        nativePhysicalPairing x d S hS hAb anchor D26 hn G part q m
          (weightCore a) (weightCore b) i z

def PhysicalPairingIntegrable (q : ℕ)
    (physicalPairing : ℕ → Core x d S hS hAb anchor D26 hn G part q →
      Core x d S hS hAb anchor D26 hn G part q → PhysicalCarrier x d part → ℝ) : Prop :=
  ∀ (m : ℕ) (a b : Core x d S hS hAb anchor D26 hn G part q),
    Integrable (physicalPairing m a b) (physicalMeasure x d S hS anchor hn G part)

def PhysicalInnerReadback (q : ℕ)
    (form : ℕ → PreInnerProductSpace.Core ℝ (Core x d S hS hAb anchor D26 hn G part q))
    (physicalPairing : ℕ → Core x d S hS hAb anchor D26 hn G part q →
      Core x d S hS hAb anchor D26 hn G part q → PhysicalCarrier x d part → ℝ) : Prop :=
  ∀ (m : ℕ) (a b : Core x d S hS hAb anchor D26 hn G part q),
    (form m).inner a b = ∫ p, physicalPairing m a b p
      ∂(physicalMeasure x d S hS anchor hn G part)

/- The original I02 norm is the actual physical-measure finite-jet form.
Compact Rellich cutoffs belong to the separate finite patch family below;
the raw atlas is not required to admit a compact global partition. -/
structure RawPhysicalNorm (W : Type*) (X : Type*) (Y : Type*)
    [AddCommGroup W] [Module ℝ W] where
  weight : X → ℝ
  weightCore : W →ₗ[ℝ] W
  form : ℕ → PreInnerProductSpace.Core ℝ W
  physicalPairing : ℕ → W → W → Y → ℝ

structure GenericPhysicalNorm (W : Type*) (X : Type*) (Y : Type*)
    [AddCommGroup W] [Module ℝ W]
    (WeightPositive WeightReadback PhysicalReadback PhysicalIntegrable PhysicalInner :
      RawPhysicalNorm W X Y → Prop)
    extends RawPhysicalNorm W X Y where
  weight_positive : WeightPositive toRawPhysicalNorm
  weight_readback : WeightReadback toRawPhysicalNorm
  physical_pairing_readback : PhysicalReadback toRawPhysicalNorm
  physical_pairing_integrable : PhysicalIntegrable toRawPhysicalNorm
  physical_inner : PhysicalInner toRawPhysicalNorm

abbrev PhysicalNorm (q : ℕ) :=
  GenericPhysicalNorm (Core x d S hS hAb anchor D26 hn G part q)
    (Carrier x d hn part) (PhysicalCarrier x d part)
    (fun N => ∀ p, 0 < N.weight p)
    (fun N => WeightCoreReadback x d S hS hAb anchor D26 hn G part q N.weight N.weightCore)
    (fun N => PhysicalPairingReadback x d S hS hAb anchor D26 hn G part q
      N.weightCore N.physicalPairing)
    (fun N => PhysicalPairingIntegrable x d S hS hAb anchor D26 hn G part q N.physicalPairing)
    (fun N => PhysicalInnerReadback x d S hS hAb anchor D26 hn G part q N.form N.physicalPairing)


end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
