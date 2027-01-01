import P053E29RootNormSpec

/- Original module P053E29RootCap: namespace/API preserved; outer scope closed as at EOF. -/
/-! C09 receives compact-band Rellich on its proper original root sector.
The full signed cap/cylinder core, all exterior degrees, actual quotient
measure and original positive weight remain those of P053E29CapReceivers.
Only the original root I12/I13 localization/reconstruction outputs are received;
the compact operator and target convergence are constructed below. -/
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
open Set Function MeasureTheory Filter
open scoped ContDiff Topology BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets NativeSobolevCompletion NativeEuclideanL2
open NativePositiveWeights
open P038.LocalizedCompletion P053.RellichNativeFinite

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
open Geometry Geometry.GG26CanonicalFibre Geometry.GG26 Geometry.GG17
open GG41Original P037OriginalFlat P037ActualNative P046RD02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open scoped P053E29Cap
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor) (hn : 0 < n)
  (G : GG41OriginalSelection x d n S hn anchor) (part : AuxiliaryComponent)
local notation "A" => atlas x d S hS anchor hn G part
local notation "V" => fibres x d S hS hAb anchor hn G part
local notation "B" => adjoint x d S hS hAb anchor hn G part
local notation "colour" => P046RD02.originalColour x d S hS hAb anchor

/- Exact original Cartan-zero root condition in every actual tensor
slot. The real and imaginary LOWER components remain unrestricted. -/

attribute [local instance] rootCoreAdd rootCoreModule
variable {q : ℕ} (N : PhysicalNorm x d S hS hAb anchor D26 hn G part q)
local notation "RF" => originalRootForm x d S hS hAb anchor D26 hn G part N

structure GenericRootI13Output (E X : Type*) [AddCommGroup E] [Module ℝ E]
    (F : ℕ → PreInnerProductSpace.Core ℝ E) (BaseUnweighted : Prop)
    (WeightReadback : (X → ℝ) → (E →ₗ[ℝ] E) → Prop) where
  base_unweighted : BaseUnweighted
  weight : X → ℝ
  weight_positive : ∀ p, 0 < weight p
  weightTest : E →ₗ[ℝ] E
  weight_readback : WeightReadback weight weightTest
  realization : ∀ m, completedCore (F m) →ₗ[ℝ] (E →ₗ[ℝ] ℝ)
  continuous_test : ∀ m a, Continuous (fun u => realization m u a)
  realization_core : ∀ m a b,
    realization m (coreInsertion (F m) a) b = (F 0).inner a (weightTest b)

abbrev RootI13Output :=
  GenericRootI13Output (originalRootCore x d S hS hAb anchor D26 hn G part q)
    (PhysicalCarrier x d part) RF (N.weight = fun _ => 1)
    (fun weight weightTest => ∀ a i z,
      (weightTest a).val.val.val i z =
        weight (physicalProjection x d hn part ((A).projection i z)) • a.val.val.val i z)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
