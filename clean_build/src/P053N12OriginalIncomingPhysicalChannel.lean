import P053E29OriginalIncomingPhysicalMetric
import P053N12OriginalIncomingPhysicalWeight
import P053E29OriginalQuotientCoefficients
import P053E29OriginalSignedHodgeLaws
import P053E29AuxiliaryGeometry
import P053N12OriginalNativeChannel
/-! Actual incoming finite-equivariant physical channel. Every geometric
field is read from the same original P037 cap, and the scalar is the N01
construction. Its measure is the original physical pushforward; the degree
normalization occurs exactly once. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingPhysicalChannel
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open P037IncomingAuxiliary P037IncomingGeometry P037OriginalFlat
open P036OriginalTargetDensity

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩
local notation "D" => P043IncomingPhysicalAtlas.cover x d n
local notation "A" => P043IncomingPhysicalAtlas.atlas x d n
local notation "g" => P043IncomingPhysicalMetric.metric x d n hn S anchor B hS
local notation "V" => nativeFibres x d S hS hAb anchor A
local notation "Bc" => P043QuotientCoefficients.adjoint x d S hS hAb anchor D26 D
local notation "R" => P043QuotientCoefficients.ordered x d S hS hAb anchor D26 D
local notation "Ra" => P043QuotientCoefficients.alternating x d S hS hAb anchor D26 D
local notation "b" => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

def channel (delta mu : ℝ) : OriginalNativeAnalyticChannel where
  Base := ActualIncomingNativeCap x d
  atlas := A
  dimension_four := rfl
  atlasLaws := P043IncomingPhysicalAtlas.laws x d n
  colour := V
  colourNormed := fun _ => inferInstance
  colourInner := fun _ => inferInstance
  adjoint := Bc
  connection := P043QuotientCoefficients.connection x d S hS hAb anchor D g
  metric := g
  reference_smooth := P039FlatSignedSource.coefficients_smooth x d S hS hAb anchor A g
  lc_smooth := P039FlatSignedSource.christoffel_smooth x d S hS hAb anchor A g
  actual_first_covariant := P043QuotientCoefficients.first_arrow x d S hS hAb anchor D26 D g
  measure := P037IncomingMeasure.physicalMeasure x d n hn S hS
  finite_on_compacts := P037IncomingMeasure.physicalMeasure_finiteOnCompacts x d n hn S anchor B hS
  ordered := R
  alternating2 := Ra 2
  hodge := P039ActualCapHodge.nativeData x d S hS hAb anchor A g b
  hodgeLaws := P043SignedHodgeLaws.laws x d S hS hAb anchor A
    (P043IncomingPhysicalAtlas.laws x d n) g b Bc (Ra 2)
  weight := P043IncomingPhysicalWeight.weight x d n hn S anchor B delta mu

def coefficientLaws (delta mu : ℝ) : NativeAdjointLaws
    (channel x d n hn S hS hAb anchor B D26 delta mu).atlas
    (channel x d n hn S hS hAb anchor B D26 delta mu).atlasLaws
    (channel x d n hn S hS hAb anchor B D26 delta mu).colour
    (channel x d n hn S hS hAb anchor B D26 delta mu).adjoint :=
  P043QuotientCoefficients.adjointLaws x d S hS hAb anchor D26 D

theorem original_weight (delta mu : ℝ) (p : ActualIncomingNativeCap x d) :
    (channel x d n hn S hS hAb anchor B D26 delta mu).weight.val
      (physicalProjection x d n p)=
      P043N01CapWeights.Incoming.value x d n hn S anchor B delta mu p :=
  P043IncomingPhysicalWeight.weight_original_readback x d n hn S anchor B delta mu p

theorem original_signed_action (delta mu : ℝ) (k : ZMod n)
    (v : InitialFibre x d S hS hAb anchor) :
    (channel x d n hn S hS hAb anchor B D26 delta mu).adjoint.deck () k v=
      signedTransport x d S hS hAb anchor D26 k v := rfl

#print axioms channel
#print axioms coefficientLaws
#print axioms original_weight
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingPhysicalChannel
