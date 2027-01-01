import P053E29OriginalCapHodge

import P037ActualOrientedReadout

/-! Actual NativeHodgeTwoData/Laws for the original calibrated auxiliary
atlases. These are the original inverse-Gram Hodge readouts, with proved
smoothness, involution, all deck directions, and all overlap directions. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P039ActualCapHodge
open P037OriginalFlat P039CalibratedHodge P037ActualNative
open Geometry Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M : Type v} [TopologicalSpace M] (A : NativeAtlasData M)
  (L : NativeAtlasLaws A) (g : NativeMetricData A)
  (b : Module.Basis (Fin 4) ℝ A.Model)

variable (hn : 0<n) (B : GG41OriginalSelection x d n S hn anchor)

/-- The actual data on each distinct original component, specialized
with the same selected cap metrics and positive orientation calibration. -/
def auxiliaryData (c : AuxiliaryComponent) :
    NativeHodgeTwoData (auxiliaryOrientedAtlas x d n hn S hS anchor B c)
      (nativeFibres x d S hS hAb anchor (auxiliaryOrientedAtlas x d n hn S hS anchor B c)) :=
  nativeData x d S hS hAb anchor (auxiliaryOrientedAtlas x d n hn S hS anchor B c)
    (auxiliaryOrientedMetric x d n hn S hS anchor B c)
    (auxiliaryOrientedBasis x d n hn S hS anchor B c)

def auxiliaryLaws (c : AuxiliaryComponent) :
    NativeHodgeTwoLaws (auxiliaryOrientedAtlas x d n hn S hS anchor B c)
      (nativeFibres x d S hS hAb anchor (auxiliaryOrientedAtlas x d n hn S hS anchor B c))
      (nativeCoefficients x d S hS hAb anchor (auxiliaryOrientedAtlas x d n hn S hS anchor B c))
      (nativeAlternating x d S hS hAb anchor (auxiliaryOrientedAtlas x d n hn S hS anchor B c) 2)
      (auxiliaryData x d S hS hAb anchor hn B c) :=
  nativeLaws x d S hS hAb anchor (auxiliaryOrientedAtlas x d n hn S hS anchor B c)
    (auxiliaryOrientedLaws x d n hn S hS anchor B c)
    (auxiliaryOrientedMetric x d n hn S hS anchor B c)
    (auxiliaryOrientedBasis x d n hn S hS anchor B c)

theorem auxiliaryData_actual (c : AuxiliaryComponent)
    (i : (auxiliaryOrientedAtlas x d n hn S hS anchor B c).Chart)
    (z : (auxiliaryOrientedAtlas x d n hn S hS anchor B c).Model)
    (T : NativeAlternating (auxiliaryOrientedAtlas x d n hn S hS anchor B c).dimension 2
      (InitialFibre x d S hS hAb anchor)) :
    (auxiliaryData x d S hS hAb anchor hn B c).star i z T =
      auxiliaryHodge2 x d n hn S hS anchor B hAb c i z T :=
  nativeData_actual x d S hS hAb anchor _ _ _ i z T

#print axioms nativeData
#print axioms nativeLaws
#print axioms auxiliaryData
#print axioms auxiliaryLaws
#print axioms auxiliaryData_actual
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P039ActualCapHodge
