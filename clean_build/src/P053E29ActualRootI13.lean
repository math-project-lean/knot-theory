import P053E29ActualPhysicalNorm
import P053E29AuxiliaryMultiplier
import P053E29I13RootSpec
import P053PhysicalCompletionRealization

/-! The same original Cartan-zero signed core in every exterior degree.
Its exact pullback norm, bounded order inclusion and original-weight test
realization are constructed. The independent de Rham input is unchanged. -/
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
  (G : GG41OriginalSelection x d n S hn anchor) (part : AuxiliaryComponent) (q : ℕ)
local notation "A" => atlas x d S hS anchor hn G part
local notation "π" => physicalProjection x d hn part
local notation "N" => actualPhysicalNorm x d S hS hAb anchor D26 hn G part q
local notation "F" => originalRootForm x d S hS hAb anchor D26 hn G part N

theorem actualRootForm_order_mono (lo hi : ℕ) (hle : lo ≤ hi)
    (a : originalRootCore x d S hS hAb anchor D26 hn G part q) :
    (F lo).inner a a ≤ (F hi).inner a a :=
  auxiliaryUnweightedForm_order_mono x d S hS hAb anchor D26 hn G part q lo hi hle a.val

def actualRootOrderMap (lo hi : ℕ) (hle : lo ≤ hi) :
    completedCore (F hi) →L[ℝ] completedCore (F lo) :=
  NativeSobolevInclusions.completionOrderMap _ _
    (actualRootForm_order_mono x d S hS hAb anchor D26 hn G part q lo hi hle)

theorem actualRootOrderMap_core (lo hi : ℕ) (hle : lo ≤ hi)
    (a : originalRootCore x d S hS hAb anchor D26 hn G part q) :
    actualRootOrderMap x d S hS hAb anchor D26 hn G part q lo hi hle
      (coreInsertion (F hi) a) = coreInsertion (F lo) a :=
  NativeSobolevInclusions.completionOrderMap_core _ _ _ a

variable (φ : PhysicalCarrier x d part → ℝ)
  (hφ : ∀ i, ContDiffOn ℝ ∞
    (fun z => φ (physicalProjection x d hn part ((atlas x d S hS anchor hn G part).projection i z)))
    ((atlas x d S hS anchor hn G part).domain i))
local notation "Wq" => auxiliaryScalarMultiplication x d S hS hAb anchor D26 hn G part φ hφ q

include hφ

def rootScalarMultiplication :
    originalRootCore x d S hS hAb anchor D26 hn G part q →ₗ[ℝ]
      originalRootCore x d S hS hAb anchor D26 hn G part q where
  toFun a := ⟨Wq a.val, by
    intro i z hz v
    rw [auxiliaryScalarMultiplication_read]
    change P046RD02.originalColour x d S hS hAb anchor
      (φ (π ((A).projection i z)) • a.val.val.val i z v) 0 = 0
    rw [map_smul,PiLp.smul_apply,a.property i z hz v,smul_zero]⟩
  map_add' a b := Subtype.ext (map_add Wq a.val b.val)
  map_smul' c a := Subtype.ext (map_smul Wq c a.val)

theorem rootScalarMultiplication_read
    (a : originalRootCore x d S hS hAb anchor D26 hn G part q) (i : (A).Chart) (z : (A).Model) :
    (rootScalarMultiplication x d S hS hAb anchor D26 hn G part q φ hφ a).val.val.val i z =
      φ (π ((A).projection i z)) • a.val.val.val i z :=
  auxiliaryScalarMultiplication_read x d S hS hAb anchor D26 hn G part φ hφ q a.val i z

variable (hpos : ∀ p, 0 < φ p)
local notation "W" => rootScalarMultiplication x d S hS hAb anchor D26 hn G part q φ hφ
local notation "D" => actualRootOrderMap x d S hS hAb anchor D26 hn G part q 0

include hpos

def actualRootI13Output :
    RootI13Output x d S hS hAb anchor D26 hn G part N where
  base_unweighted := rfl
  weight := φ
  weight_positive := hpos
  weightTest := W
  weight_readback := rootScalarMultiplication_read x d S hS hAb anchor D26 hn G part q φ hφ
  realization := fun m => P053.PhysicalCompletionRealization.realization
    (F 0) (F m) (D m (Nat.zero_le m)) W
  continuous_test := fun m a => P053.PhysicalCompletionRealization.continuous_test
    (F 0) (F m) (D m (Nat.zero_le m)) W a
  realization_core := fun m a b => P053.PhysicalCompletionRealization.core_readback
    (F 0) (F m) (D m (Nat.zero_le m)) W
    (actualRootOrderMap_core x d S hS hAb anchor D26 hn G part q 0 m (Nat.zero_le m)) a b

#print axioms actualRootOrderMap_core
#print axioms rootScalarMultiplication
#print axioms actualRootI13Output
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
