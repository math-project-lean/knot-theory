import P053E29PhysicalNormSpec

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

structure GenericSourceI13Output (E X : Type*) [AddCommGroup E] [Module ℝ E]
    (F : ℕ → PreInnerProductSpace.Core ℝ E) (BaseUnweighted : Prop)
    (WeightReadback : (X → ℝ) → (E →ₗ[ℝ] E) → Prop) (Pairing : E → E → ℝ) where
  base_unweighted : BaseUnweighted
  weight : X → ℝ
  weight_positive : ∀ p, 0 < weight p
  weightTest : E →ₗ[ℝ] E
  weightTest_readback : WeightReadback weight weightTest
  realization : ∀ m, completedCore (F m) →ₗ[ℝ] (E →ₗ[ℝ] ℝ)
  continuous_test : ∀ m a, Continuous (fun u => realization m u a)
  realization_core : ∀ m a b,
    realization m (coreInsertion (F m) a) b = Pairing a (weightTest b)

abbrev SourceI13Output (N : PhysicalNorm x d S hS hAb anchor D26 hn G part 1) :=
  GenericSourceI13Output (Core x d S hS hAb anchor D26 hn G part 1)
    (PhysicalCarrier x d part) N.form (N.weight = fun _ => 1)
    (fun weight weightTest => ∀ a i z,
      (weightTest a).val.val i z = weight
        (physicalProjection x d hn part ((A).projection i z)) • a.val.val i z)
    (fun a b => ∫ p, N.physicalPairing 0 a b p
      ∂(physicalMeasure x d S hS anchor hn G part))


end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
