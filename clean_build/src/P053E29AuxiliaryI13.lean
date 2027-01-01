import P053E29NativeSourceDistribution
import P053E29NativeTargetDistribution
import P053E29NativeRootDistribution
import P053CompletionGraphTransport

/-! Actual auxiliary I13 carriers. The only weight input is the original
positive physical scalar with its native chart smoothness. The finite-jet
norms, signed core, calibrated Hodge and distribution realization are all
the constructed original producers. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function MeasureTheory Manifold
open scoped ContDiff Topology Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
open Geometry Geometry.GG26CanonicalFibre Geometry.GG26 Geometry.GG17
open GG41Original GG41Product P037OriginalFlat P037ActualNative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open NativeSobolevCompletion I13OriginalWeightedTransport NativePositiveWeights

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor) (hn : 0 < n)
  (G : GG41OriginalSelection x d n S hn anchor) (part : AuxiliaryComponent)

local notation "N" q => actualPhysicalNorm x d S hS hAb anchor D26 hn G part q
local notation "H" => originalHodgeTwo x d S hS hAb anchor hn G part

def actualTargetI13Output (φ : PhysicalCarrier x d part → ℝ) (hpos : ∀ p, 0 < φ p)
    (hφ : ∀ i, ContDiffOn ℝ ∞
      (fun z => φ (physicalProjection x d hn part ((atlas x d S hS anchor hn G part).projection i z)))
      ((atlas x d S hS anchor hn G part).domain i)) :
    TargetI13Output x d S hS hAb anchor D26 hn G part H (N 0) (N 2) :=
  constructedTargetI13Output x d S hS hAb anchor D26 hn G part H
    (φ := φ) (hφ := hφ) (hpos := hpos)
    (hH := fun i z _ a => originalHodgeTwo_readback x d S hS hAb anchor hn G part i z a)

theorem actualTargetI13Output_weight (φ : PhysicalCarrier x d part → ℝ) (hpos : ∀ p, 0 < φ p)
    (hφ : ∀ i, ContDiffOn ℝ ∞
      (fun z => φ (physicalProjection x d hn part ((atlas x d S hS anchor hn G part).projection i z)))
      ((atlas x d S hS anchor hn G part).domain i)) :
    (actualTargetI13Output x d S hS hAb anchor D26 hn G part φ hpos hφ).weight = φ := rfl

variable (φ : PhysicalCarrier x d part → ℝ) (hpos : ∀ p, 0 < φ p)
  (hφ : ∀ i, ContDiffOn ℝ ∞
    (fun z => φ (physicalProjection x d hn part ((atlas x d S hS anchor hn G part).projection i z)))
    ((atlas x d S hS anchor hn G part).domain i))

abbrev ActualGenuineCore := GenuineCore x d S hS hAb anchor D26 hn G part H

abbrev ActualSourceWeighted (m : ℕ) :=
  ActualNativeSourceWeighted x d S hS hAb anchor D26 hn G part φ hpos hφ m

def actualSourceTransport (m : ℕ) : completedCore ((N 1).form m) ≃ₗᵢ[ℝ]
    ActualSourceWeighted x d S hS hAb anchor D26 hn G part φ hpos hφ m :=
  actualNativeSourceTransport x d S hS hAb anchor D26 hn G part φ hpos hφ m

abbrev ActualTargetWeighted (m : ℕ) :=
  ConstructedNativeTargetWeighted x d S hS hAb anchor D26 hn G part H φ hpos hφ m

def actualTargetTransport (m : ℕ) :
    completedCore (genuineForm x d S hS hAb anchor D26 hn G part H (N 0) (N 2) m) ≃ₗᵢ[ℝ]
      ActualTargetWeighted x d S hS hAb anchor D26 hn G part φ hpos hφ m :=
  constructedNativeTargetTransport x d S hS hAb anchor D26 hn G part H φ hpos hφ m

abbrev ActualRootWeighted (q m : ℕ) :=
  ActualNativeRootWeighted x d S hS hAb anchor D26 hn G part q φ hpos hφ m

def actualRootTransport (q m : ℕ) :
    completedCore (originalRootForm x d S hS hAb anchor D26 hn G part (N q) m) ≃ₗᵢ[ℝ]
      ActualRootWeighted x d S hS hAb anchor D26 hn G part φ hpos hφ q m :=
  actualNativeRootTransport x d S hS hAb anchor D26 hn G part q φ hpos hφ m

theorem actual_auxiliary_same_weight :
    (actualSourceI13Output x d S hS hAb anchor D26 hn G part φ hpos hφ).weight =
      (actualTargetI13Output x d S hS hAb anchor D26 hn G part φ hpos hφ).weight := rfl

#print axioms actualTargetI13Output
#print axioms actualSourceTransport
#print axioms actualTargetTransport
#print axioms actualRootTransport
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
