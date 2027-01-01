import P037ActualSignedBundles
import P037AuxiliaryTensorReadout
import P037ActualCylinderMetrics

/-! The concrete four auxiliary tensor connections.  Each uses the actual
side-specific cap/cylinder atlas and the actual metric already constructed
from the one original B.  The original coefficient connection is the proved
flat reference, while every covariant tensor slot retains the actual base
Levi-Civita term. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ActualNative
open Geometry Geometry.GG41Original Geometry.GG41Product P037OriginalFlat
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

def auxiliaryRawAtlas : (c : AuxiliaryComponent) → NativeAtlasData (AuxiliaryCarrier x d n hn c)
  | .outgoingCap => P037OutgoingAtlas.nativeAtlas x d n hn S anchor B hS
  | .incomingCap => P037IncomingShort.nativeAtlas x d B.gamma B.gamma_pos B.gamma_lt_width.le
  | .outgoingCylinder => outgoingCylinderNativeAtlas x d n hn
  | .incomingCylinder => incomingCylinderNativeAtlas

theorem auxiliaryRawAtlas_dimension (c : AuxiliaryComponent) :
    (auxiliaryRawAtlas x d n hn S hS anchor B c).dimension=4 := by
  cases c <;> rfl

def auxiliaryRawMetric : (c : AuxiliaryComponent) →
    NativeMetricData (auxiliaryRawAtlas x d n hn S hS anchor B c)
  | .outgoingCap => P037OutgoingMetric.nativeMetric x d n hn S anchor B hS
  | .incomingCap => P037IncomingMetric.nativeMetric x d n hn S anchor B hS
  | .outgoingCylinder => P037CylinderMetric.outgoingCylinder x d n hn S anchor B
  | .incomingCylinder => P037CylinderMetric.incomingCylinder x d n hn S hS

variable (hAb : AbelianBoundary S)

def auxiliaryCoefficients (c : AuxiliaryComponent) :=
  nativeCoefficients x d S hS hAb anchor (auxiliaryRawAtlas x d n hn S hS anchor B c)

def auxiliaryOrdered (c : AuxiliaryComponent) (r : ℕ) :=
  nativeOrdered x d S hS hAb anchor (auxiliaryRawAtlas x d n hn S hS anchor B c) r

def auxiliaryOrderedDerivative (c : AuxiliaryComponent) {r : ℕ}
    (i : (auxiliaryRawAtlas x d n hn S hS anchor B c).Chart)
    (s : (auxiliaryRawAtlas x d n hn S hS anchor B c).Model →
      NativeOrdered (auxiliaryRawAtlas x d n hn S hS anchor B c).dimension r
        (InitialFibre x d S hS hAb anchor)) :=
  orderedFlatDerivative x d S hS hAb anchor (auxiliaryRawAtlas x d n hn S hS anchor B c)
    (auxiliaryRawMetric x d n hn S hS anchor B c) i s

theorem auxiliaryOrderedDerivative_all_slots (c : AuxiliaryComponent) {r : ℕ}
    (i : (auxiliaryRawAtlas x d n hn S hS anchor B c).Chart)
    (s : (auxiliaryRawAtlas x d n hn S hS anchor B c).Model →
      NativeOrdered (auxiliaryRawAtlas x d n hn S hS anchor B c).dimension r
        (InitialFibre x d S hS hAb anchor))
    (z : (auxiliaryRawAtlas x d n hn S hS anchor B c).Model)
    (b : Fin (r+1) → (auxiliaryRawAtlas x d n hn S hS anchor B c).Model) :
    auxiliaryOrderedDerivative x d n hn S hS anchor B hAb c i s z b =
      fderiv ℝ s z (b 0) (Fin.tail b) -
        ∑ j, s z (Function.update (Fin.tail b) j
          (P026LC.nativeLC (auxiliaryRawAtlas x d n hn S hS anchor B c)
            (auxiliaryRawMetric x d n hn S hS anchor B c) i z (b 0) (b j.succ))) :=
  orderedFlatDerivative_all_slots x d S hS hAb anchor
    (auxiliaryRawAtlas x d n hn S hS anchor B c) (auxiliaryRawMetric x d n hn S hS anchor B c)
    i s z b

theorem auxiliaryOrderedDerivative_arrow (c : AuxiliaryComponent) {r : ℕ}
    (a : (auxiliaryRawAtlas x d n hn S hS anchor B c).Arrow)
    (z : (auxiliaryRawAtlas x d n hn S hS anchor B c).Model)
    (hz : z ∈ (auxiliaryRawAtlas x d n hn S hS anchor B c).arrowDomain a)
    (s t : (auxiliaryRawAtlas x d n hn S hS anchor B c).Model →
      NativeOrdered (auxiliaryRawAtlas x d n hn S hS anchor B c).dimension r
        (InitialFibre x d S hS hAb anchor))
    (hs : ContDiffOn ℝ ∞ s ((auxiliaryRawAtlas x d n hn S hS anchor B c).domain
      ((auxiliaryRawAtlas x d n hn S hS anchor B c).sourceChart a)))
    (ht : ContDiffOn ℝ ∞ t ((auxiliaryRawAtlas x d n hn S hS anchor B c).domain
      ((auxiliaryRawAtlas x d n hn S hS anchor B c).targetChart a)))
    (hread : ∀ y ∈ (auxiliaryRawAtlas x d n hn S hS anchor B c).arrowDomain a,
      t ((auxiliaryRawAtlas x d n hn S hS anchor B c).arrow a y) =
        (auxiliaryOrdered x d n hn S hS anchor B hAb c r).overlap a y (s y)) :
    auxiliaryOrderedDerivative x d n hn S hS anchor B hAb c
      ((auxiliaryRawAtlas x d n hn S hS anchor B c).targetChart a) t
        ((auxiliaryRawAtlas x d n hn S hS anchor B c).arrow a z) =
      (auxiliaryOrdered x d n hn S hS anchor B hAb c (r+1)).overlap a z
        (auxiliaryOrderedDerivative x d n hn S hS anchor B hAb c
          ((auxiliaryRawAtlas x d n hn S hS anchor B c).sourceChart a) s z) :=
  orderedFlatDerivative_arrow x d S hS hAb anchor
    (auxiliaryRawAtlas x d n hn S hS anchor B c) (auxiliaryRawMetric x d n hn S hS anchor B c)
    a z hz s t hs ht hread

#print axioms auxiliaryRawMetric
#print axioms auxiliaryOrderedDerivative_all_slots
#print axioms auxiliaryOrderedDerivative_arrow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ActualNative
