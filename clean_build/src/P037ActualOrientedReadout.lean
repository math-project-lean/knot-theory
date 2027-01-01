import P037ActualTensorConnections
import P037ProductOriented
import P037IncomingOriented
import P053E29OriginalOutgoingOriented
import P037NativeHodgeReadout

/-! All four actual auxiliary geometries have positive calibrated native
atlases and their literal prescribed metrics. These dictionaries supply
actual rank-three coefficients, every ordered tensor slot, and genuine
metric Hodge output forms. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ActualNative
open Geometry Geometry.GG41Original Geometry.GG41Product P037OriginalFlat
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

def auxiliaryOrientedAtlas : (c : AuxiliaryComponent) → NativeAtlasData (AuxiliaryCarrier x d n hn c)
  | .outgoingCap => P037OutgoingOriented.nativeAtlas x d n hn S anchor B hS
  | .incomingCap => P037IncomingOriented.nativeAtlas x d B.gamma B.gamma_pos B.gamma_lt_width.le
  | .outgoingCylinder => P037ProductOriented.outgoingCylinderAtlas x d n hn
  | .incomingCylinder => P037ProductOriented.incomingCylinderAtlas

theorem auxiliaryOrientedAtlas_dimension (c : AuxiliaryComponent) :
    (auxiliaryOrientedAtlas x d n hn S hS anchor B c).dimension=4 := by
  cases c <;> rfl

def auxiliaryOrientedLaws : (c : AuxiliaryComponent) →
    NativeAtlasLaws (auxiliaryOrientedAtlas x d n hn S hS anchor B c)
  | .outgoingCap => P037OutgoingOriented.laws x d n hn S anchor B hS
  | .incomingCap => P037IncomingOriented.laws x d B.gamma B.gamma_pos B.gamma_lt_width.le
  | .outgoingCylinder => P037ProductOriented.outgoingCylinderLaws x d n hn
  | .incomingCylinder => P037ProductOriented.incomingCylinderLaws

def auxiliaryOrientedMetric : (c : AuxiliaryComponent) →
    NativeMetricData (auxiliaryOrientedAtlas x d n hn S hS anchor B c)
  | .outgoingCap => P037OutgoingOriented.nativeMetric x d n hn S anchor B hS
  | .incomingCap => P037IncomingOriented.nativeMetric x d n hn S anchor B hS
  | .outgoingCylinder => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor B
  | .incomingCylinder => P037ProductOriented.incomingCylinderMetric x d n hn S hS

def auxiliaryOrientedBasis (c : AuxiliaryComponent) :
    Module.Basis (Fin 4) ℝ (auxiliaryOrientedAtlas x d n hn S hS anchor B c).Model := by
  cases c <;> exact (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

variable (hAb : AbelianBoundary S)

def auxiliaryOrientedCoefficients (c : AuxiliaryComponent) :=
  nativeCoefficients x d S hS hAb anchor (auxiliaryOrientedAtlas x d n hn S hS anchor B c)

def auxiliaryOrientedCoefficientLaws (c : AuxiliaryComponent) :=
  nativeCoefficientLaws x d S hS hAb anchor (auxiliaryOrientedAtlas x d n hn S hS anchor B c)
    (auxiliaryOrientedLaws x d n hn S hS anchor B c)

def auxiliaryHodge0 (c : AuxiliaryComponent) :=
  nativeHodge0 x d S hS hAb anchor (auxiliaryOrientedAtlas x d n hn S hS anchor B c)
    (auxiliaryOrientedMetric x d n hn S hS anchor B c)
    (auxiliaryOrientedBasis x d n hn S hS anchor B c)

def auxiliaryHodge1 (c : AuxiliaryComponent) :=
  nativeHodge1 x d S hS hAb anchor (auxiliaryOrientedAtlas x d n hn S hS anchor B c)
    (auxiliaryOrientedMetric x d n hn S hS anchor B c)
    (auxiliaryOrientedBasis x d n hn S hS anchor B c)

def auxiliaryHodge2 (c : AuxiliaryComponent) :=
  nativeHodge2 x d S hS hAb anchor (auxiliaryOrientedAtlas x d n hn S hS anchor B c)
    (auxiliaryOrientedMetric x d n hn S hS anchor B c)
    (auxiliaryOrientedBasis x d n hn S hS anchor B c)

def auxiliaryHodge0_all_slots (c : AuxiliaryComponent) :=
  nativeHodge0_arrow_all_slots x d S hS hAb anchor
    (auxiliaryOrientedAtlas x d n hn S hS anchor B c)
    (auxiliaryOrientedLaws x d n hn S hS anchor B c)
    (auxiliaryOrientedMetric x d n hn S hS anchor B c)
    (auxiliaryOrientedBasis x d n hn S hS anchor B c)

def auxiliaryHodge1_all_slots (c : AuxiliaryComponent) :=
  nativeHodge1_arrow_all_slots x d S hS hAb anchor
    (auxiliaryOrientedAtlas x d n hn S hS anchor B c)
    (auxiliaryOrientedLaws x d n hn S hS anchor B c)
    (auxiliaryOrientedMetric x d n hn S hS anchor B c)
    (auxiliaryOrientedBasis x d n hn S hS anchor B c)

def auxiliaryHodge2_arrow (c : AuxiliaryComponent) :=
  nativeHodge2_arrow x d S hS hAb anchor
    (auxiliaryOrientedAtlas x d n hn S hS anchor B c)
    (auxiliaryOrientedLaws x d n hn S hS anchor B c)
    (auxiliaryOrientedMetric x d n hn S hS anchor B c)
    (auxiliaryOrientedBasis x d n hn S hS anchor B c)

def auxiliaryHodge2_all_slots (c : AuxiliaryComponent) :=
  nativeHodge2_arrow_all_slots x d S hS hAb anchor
    (auxiliaryOrientedAtlas x d n hn S hS anchor B c)
    (auxiliaryOrientedLaws x d n hn S hS anchor B c)
    (auxiliaryOrientedMetric x d n hn S hS anchor B c)
    (auxiliaryOrientedBasis x d n hn S hS anchor B c)

#print axioms auxiliaryOrientedLaws
#print axioms auxiliaryOrientedMetric
#print axioms auxiliaryOrientedCoefficientLaws
#print axioms auxiliaryHodge0_all_slots
#print axioms auxiliaryHodge1_all_slots
#print axioms auxiliaryHodge2_arrow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ActualNative
