import P053E29GenuineNormSpec
import P053E29AuxiliaryStar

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

variable (H : NativeHodgeTwoData (atlas x d S hS anchor hn G part)
  (fibres x d S hS hAb anchor hn G part))

variable (N0 : PhysicalNorm x d S hS hAb anchor D26 hn G part 0)
  (N2 : PhysicalNorm x d S hS hAb anchor D26 hn G part 2)

structure GenericTargetI13Output (E X : Type*) [AddCommGroup E] [Module ℝ E]
    (F : ℕ → PreInnerProductSpace.Core ℝ E) (ActualHodge ScalarUnweighted FormUnweighted : Prop)
    (ScalarReadback FormReadback : (X → ℝ) → (E →ₗ[ℝ] E) → Prop) where
  actualHodge : ActualHodge
  scalar_unweighted : ScalarUnweighted
  form_unweighted : FormUnweighted
  weight : X → ℝ
  weight_positive : ∀ p, 0 < weight p
  weightTest : E →ₗ[ℝ] E
  scalar_readback : ScalarReadback weight weightTest
  form_readback : FormReadback weight weightTest
  realization : ∀ m, completedCore (F m) →ₗ[ℝ] (E →ₗ[ℝ] ℝ)
  continuous_test : ∀ m a, Continuous (fun u => realization m u a)
  realization_core : ∀ m a b,
    realization m (coreInsertion (F m) a) b = (F 0).inner a (weightTest b)

abbrev TargetI13Output :=
  GenericTargetI13Output (GenuineCore x d S hS hAb anchor D26 hn G part H)
    (PhysicalCarrier x d part) (genuineForm x d S hS hAb anchor D26 hn G part H N0 N2)
    (∀ i z, z ∈ (A).domain i → ∀ a : NativeAlternating (A).dimension 2 (V i),
      H.star i z a = originalStarField x d S hS hAb anchor hn G part i z a)
    (N0.weight = fun _ => 1) (N2.weight = fun _ => 1)
    (fun weight weightTest => ∀ a i z, (weightTest a).1.val.val i z =
      weight (physicalProjection x d hn part ((A).projection i z)) • a.1.val.val i z)
    (fun weight weightTest => ∀ a i z, (weightTest a).2.val.val.val i z =
      weight (physicalProjection x d hn part ((A).projection i z)) • a.2.val.val.val i z)


end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
