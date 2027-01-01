import P053E29ActualPhysicalNorm
import P053E29AuxiliaryMultiplier
import P053E29I13TargetSpec
import P053PhysicalCompletionRealization

/-! Construct the genuine scalar plus signed self-dual target I13
realization from the two actual physical finite-jet forms.  The selected
actual Hodge is supplied with its literal inverse-Gram readback. -/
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
local notation "V" => fibres x d S hS hAb anchor hn G part
local notation "π" => physicalProjection x d hn part
variable (H : NativeHodgeTwoData (atlas x d S hS anchor hn G part) (fibres x d S hS hAb anchor hn G part))
local notation "N0" => actualPhysicalNorm x d S hS hAb anchor D26 hn G part 0
local notation "N2" => actualPhysicalNorm x d S hS hAb anchor D26 hn G part 2
local notation "F" => genuineForm x d S hS hAb anchor D26 hn G part H N0 N2

theorem actualGenuineForm_order_mono (lo hi : ℕ) (hle : lo ≤ hi)
    (a : GenuineCore x d S hS hAb anchor D26 hn G part H) :
    (F lo).inner a a ≤ (F hi).inner a a := by
  exact add_le_add
    (auxiliaryUnweightedForm_order_mono x d S hS hAb anchor D26 hn G part 0 lo hi hle a.1)
    (auxiliaryUnweightedForm_order_mono x d S hS hAb anchor D26 hn G part 2 lo hi hle a.2.val)

def actualGenuineOrderMap (lo hi : ℕ) (hle : lo ≤ hi) :
    completedCore (F hi) →L[ℝ] completedCore (F lo) :=
  NativeSobolevInclusions.completionOrderMap _ _
    (actualGenuineForm_order_mono x d S hS hAb anchor D26 hn G part H lo hi hle)

theorem actualGenuineOrderMap_core (lo hi : ℕ) (hle : lo ≤ hi)
    (a : GenuineCore x d S hS hAb anchor D26 hn G part H) :
    actualGenuineOrderMap x d S hS hAb anchor D26 hn G part H lo hi hle
      (coreInsertion (F hi) a) = coreInsertion (F lo) a :=
  NativeSobolevInclusions.completionOrderMap_core _ _ _ a

variable (φ : PhysicalCarrier x d part → ℝ)
  (hφ : ∀ i, ContDiffOn ℝ ∞
    (fun z => φ (physicalProjection x d hn part ((atlas x d S hS anchor hn G part).projection i z)))
    ((atlas x d S hS anchor hn G part).domain i))
local notation "W0" => auxiliaryScalarMultiplication x d S hS hAb anchor D26 hn G part φ hφ 0
local notation "W2" => auxiliaryScalarMultiplication x d S hS hAb anchor D26 hn G part φ hφ 2

include hφ

def selfDualScalarMultiplication :
    signedSelfDual x d S hS hAb anchor D26 hn G part H →ₗ[ℝ]
      signedSelfDual x d S hS hAb anchor D26 hn G part H where
  toFun a := ⟨W2 a.val, by
    change ∀ i z, z ∈ (A).domain i →
      H.star i z ((W2 a.val).val.val i z) = (W2 a.val).val.val i z
    intro i z hz
    rw [auxiliaryScalarMultiplication_read]
    rw [map_smul]
    exact congrArg (fun v => φ (π ((A).projection i z)) • v) (a.property i z hz)⟩
  map_add' a b := Subtype.ext (map_add W2 a.val b.val)
  map_smul' c a := Subtype.ext (map_smul W2 c a.val)

def genuineScalarMultiplication :
    GenuineCore x d S hS hAb anchor D26 hn G part H →ₗ[ℝ]
      GenuineCore x d S hS hAb anchor D26 hn G part H :=
  LinearMap.prodMap W0
    (selfDualScalarMultiplication x d S hS hAb anchor D26 hn G part H φ hφ)

theorem genuineScalarMultiplication_scalar_read
    (a : GenuineCore x d S hS hAb anchor D26 hn G part H) (i : (A).Chart) (z : (A).Model) :
    (genuineScalarMultiplication x d S hS hAb anchor D26 hn G part H φ hφ a).1.val.val i z =
      φ (π ((A).projection i z)) • a.1.val.val i z :=
  auxiliaryScalarMultiplication_read x d S hS hAb anchor D26 hn G part φ hφ 0 a.1 i z

theorem genuineScalarMultiplication_form_read
    (a : GenuineCore x d S hS hAb anchor D26 hn G part H) (i : (A).Chart) (z : (A).Model) :
    (genuineScalarMultiplication x d S hS hAb anchor D26 hn G part H φ hφ a).2.val.val.val i z =
      φ (π ((A).projection i z)) • a.2.val.val.val i z :=
  auxiliaryScalarMultiplication_read x d S hS hAb anchor D26 hn G part φ hφ 2 a.2.val i z

variable (hpos : ∀ p, 0 < φ p)
  (hH : ∀ i z, z ∈ (atlas x d S hS anchor hn G part).domain i →
    ∀ a : NativeAlternating (atlas x d S hS anchor hn G part).dimension 2 ((fibres x d S hS hAb anchor hn G part) i),
    H.star i z a = originalStarField x d S hS hAb anchor hn G part i z a)
local notation "W" => genuineScalarMultiplication x d S hS hAb anchor D26 hn G part H φ hφ
local notation "D" => actualGenuineOrderMap x d S hS hAb anchor D26 hn G part H 0

include hpos hH

def constructedTargetI13Output :
    TargetI13Output x d S hS hAb anchor D26 hn G part H N0 N2 where
  actualHodge := hH
  scalar_unweighted := rfl
  form_unweighted := rfl
  weight := φ
  weight_positive := hpos
  weightTest := W
  scalar_readback := genuineScalarMultiplication_scalar_read x d S hS hAb anchor D26 hn G part H φ hφ
  form_readback := genuineScalarMultiplication_form_read x d S hS hAb anchor D26 hn G part H φ hφ
  realization := fun m => P053.PhysicalCompletionRealization.realization
    (F 0) (F m) (D m (Nat.zero_le m)) W
  continuous_test := fun m a => P053.PhysicalCompletionRealization.continuous_test
    (F 0) (F m) (D m (Nat.zero_le m)) W a
  realization_core := fun m a b => P053.PhysicalCompletionRealization.core_readback
    (F 0) (F m) (D m (Nat.zero_le m)) W
    (actualGenuineOrderMap_core x d S hS hAb anchor D26 hn G part H 0 m (Nat.zero_le m)) a b

#print axioms actualGenuineOrderMap_core
#print axioms genuineScalarMultiplication
#print axioms constructedTargetI13Output
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E29Cap
