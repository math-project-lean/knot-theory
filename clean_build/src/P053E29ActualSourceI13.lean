import P053E29ActualPhysicalNorm
import P053E29AuxiliaryMultiplier
import P053E29I13SourceSpec
import P053PhysicalCompletionRealization

/-! The original source I13 output on the four auxiliary carriers is
constructed from the actual physical norm and the given original smooth
positive physical weight. No realization or bounded order inclusion is
an additional input. -/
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
open NativeSobolevCompletion

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor) (hn : 0 < n)
  (G : GG41OriginalSelection x d n S hn anchor) (part : AuxiliaryComponent)
local notation "A" => atlas x d S hS anchor hn G part
local notation "π" => physicalProjection x d hn part
local notation "F" => auxiliaryUnweightedForm x d S hS hAb anchor D26 hn G part 1

variable (φ : PhysicalCarrier x d part → ℝ) (hpos : ∀ p, 0 < φ p)
  (hφ : ∀ i, ContDiffOn ℝ ∞
    (fun z => φ (physicalProjection x d hn part ((atlas x d S hS anchor hn G part).projection i z)))
    ((atlas x d S hS anchor hn G part).domain i))
local notation "W" => auxiliaryScalarMultiplication x d S hS hAb anchor D26 hn G part φ hφ 1
local notation "D" => auxiliaryOrderMap x d S hS hAb anchor D26 hn G part 1 0

include hpos hφ

def actualSourceI13Output :
    SourceI13Output x d S hS hAb anchor D26 hn G part
      (actualPhysicalNorm x d S hS hAb anchor D26 hn G part 1) where
  base_unweighted := rfl
  weight := φ
  weight_positive := hpos
  weightTest := W
  weightTest_readback := auxiliaryScalarMultiplication_read x d S hS hAb anchor D26 hn G part φ hφ 1
  realization := fun m => P053.PhysicalCompletionRealization.realization
    (F 0) (F m) (D m (Nat.zero_le m)) W
  continuous_test := fun m a => P053.PhysicalCompletionRealization.continuous_test
    (F 0) (F m) (D m (Nat.zero_le m)) W a
  realization_core := by
    intro m a b
    exact (P053.PhysicalCompletionRealization.core_readback
      (F 0) (F m) (D m (Nat.zero_le m)) W
      (auxiliaryOrderMap_core x d S hS hAb anchor D26 hn G part 1 0 m (Nat.zero_le m)) a b).trans
        (auxiliaryUnweightedForm_inner_physical x d S hS hAb anchor D26 hn G part 1 0 a (W b))

theorem actualSourceI13Output_weight :
    (actualSourceI13Output x d S hS hAb anchor D26 hn G part φ hpos hφ).weight = φ := rfl

#print axioms actualSourceI13Output
#print axioms actualSourceI13Output_weight
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
