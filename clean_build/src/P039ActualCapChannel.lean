import P039ActualCapHodge
import P053OriginalCapWeights
import P039ActualCapMeasure
import P053E29OriginalFlatSignedFoundation
import P039OriginalChannelOperator

/-! The two literal original C19 native analytic channels. Every field is
built from the same selected incoming/outgoing cap, original positive atlas,
metric and normalized native physical measure. In particular actual Hodge
laws and first-covariant-arrow laws are produced internally; none is a new
analytic assumption. The original global signed core is subsequently
realized as its closed subspace of this unchanged I13 ambient source. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
open Set Function MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P039ActualCapChannel
open P037OriginalFlat P037ActualNative P039FlatSignedSource P036OriginalTargetDensity
open P039OriginalChannelOperator P037IncomingAuxiliary
open Geometry Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

namespace Incoming
local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩
local notation "A" => P037IncomingOriented.nativeAtlas x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "L" => P037IncomingOriented.laws x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "g" => P037IncomingOriented.nativeMetric x d n hn S anchor B hS
local notation "V" => nativeFibres x d S hS hAb anchor A
local notation "Bc" => nativeCoefficients x d S hS hAb anchor A

def channel (delta : ℝ) : OriginalNativeAnalyticChannel where
  Base := ActualIncomingNativeCap x d
  atlas := A
  dimension_four := rfl
  atlasLaws := L
  colour := V
  colourNormed := fun _ => inferInstance
  colourInner := fun _ => inferInstance
  adjoint := Bc
  connection := coefficients x d S hS hAb anchor A g
  metric := g
  reference_smooth := coefficients_smooth x d S hS hAb anchor A g
  lc_smooth := christoffel_smooth x d S hS hAb anchor A g
  actual_first_covariant := first_arrow x d S hS hAb anchor A g
  measure := P039ActualCapMeasure.Incoming.physicalNativeMeasure x d n hn S hS
  finite_on_compacts := P039ActualCapMeasure.Incoming.physicalNativeMeasure_finite
    x d n hn S hS anchor B
  ordered := nativeOrdered x d S hS hAb anchor A
  alternating2 := nativeAlternating x d S hS hAb anchor A 2
  hodge := P039ActualCapHodge.auxiliaryData x d S hS hAb anchor hn B .incomingCap
  hodgeLaws := P039ActualCapHodge.auxiliaryLaws x d S hS hAb anchor hn B .incomingCap
  weight := P039ActualCapWeights.Incoming.weight x d n hn S anchor B delta

def coefficientLaws (delta : ℝ) : NativeAdjointLaws
    (channel x d n hn S hS hAb anchor B delta).atlas
    (channel x d n hn S hS hAb anchor B delta).atlasLaws
    (channel x d n hn S hS hAb anchor B delta).colour
    (channel x d n hn S hS hAb anchor B delta).adjoint :=
  nativeCoefficientLaws x d S hS hAb anchor A L

/-- Literal original weighted normalized first differential. -/
def weightedCore (delta : ℝ) :=
  weightedNormalizedCore (channel x d n hn S hS hAb anchor B delta)
    (coefficientLaws x d n hn S hS hAb anchor B delta)

#print axioms channel
#print axioms coefficientLaws
#print axioms weightedCore
end Incoming

namespace Outgoing
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : MeasurableSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := ⟨rfl⟩
local notation "A" => P037OutgoingOriented.nativeAtlas x d n hn S anchor B hS
local notation "L" => P037OutgoingOriented.laws x d n hn S anchor B hS
local notation "g" => P037OutgoingOriented.nativeMetric x d n hn S anchor B hS
local notation "V" => nativeFibres x d S hS hAb anchor A
local notation "Bc" => nativeCoefficients x d S hS hAb anchor A

def channel (delta : ℝ) : OriginalNativeAnalyticChannel where
  Base := ActualOutgoingAuxiliaryNativeCap x d n hn
  atlas := A
  dimension_four := rfl
  atlasLaws := L
  colour := V
  colourNormed := fun _ => inferInstance
  colourInner := fun _ => inferInstance
  adjoint := Bc
  connection := coefficients x d S hS hAb anchor A g
  metric := g
  reference_smooth := coefficients_smooth x d S hS hAb anchor A g
  lc_smooth := christoffel_smooth x d S hS hAb anchor A g
  actual_first_covariant := first_arrow x d S hS hAb anchor A g
  measure := P039ActualCapMeasure.Outgoing.physicalNativeMeasure x d n hn S anchor B
  finite_on_compacts := P039ActualCapMeasure.Outgoing.physicalNativeMeasure_finite
    x d n hn S anchor B
  ordered := nativeOrdered x d S hS hAb anchor A
  alternating2 := nativeAlternating x d S hS hAb anchor A 2
  hodge := P039ActualCapHodge.auxiliaryData x d S hS hAb anchor hn B .outgoingCap
  hodgeLaws := P039ActualCapHodge.auxiliaryLaws x d S hS hAb anchor hn B .outgoingCap
  weight := P039ActualCapWeights.Outgoing.weight x d n hn S hS anchor B delta

def coefficientLaws (delta : ℝ) : NativeAdjointLaws
    (channel x d n hn S hS hAb anchor B delta).atlas
    (channel x d n hn S hS hAb anchor B delta).atlasLaws
    (channel x d n hn S hS hAb anchor B delta).colour
    (channel x d n hn S hS hAb anchor B delta).adjoint :=
  nativeCoefficientLaws x d S hS hAb anchor A L

def weightedCore (delta : ℝ) :=
  weightedNormalizedCore (channel x d n hn S hS hAb anchor B delta)
    (coefficientLaws x d n hn S hS hAb anchor B delta)

#print axioms channel
#print axioms coefficientLaws
#print axioms weightedCore
end Outgoing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P039ActualCapChannel
