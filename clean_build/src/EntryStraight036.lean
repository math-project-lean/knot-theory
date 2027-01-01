import SigmaCap036
import EntryCharts036
import P053E29OriginalIncomingPhysicalMetric
import MetricPost036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry


open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open P037NativeAtlas P037ActualNative P037OriginalFlat P037IncomingGeometry P037IncomingAuxiliary
open Geometry.GG41Original GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open SourcePositiveMetricGram
open Manifold
open scoped Manifold
open P037IncomingShort
open P037Postings
open Geometry.GG26CanonicalFibre
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open P037SameWitness
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local notation "NN" => ActualIncomingNativeCap x d
local notation "OO" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "π₁" => physicalProjection x d n
local notation "π₂" => outgoingNativeToPhysical x d n hn
local notation "c₁" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "c₂" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "μ₁" => P037IncomingMeasure.nativeMeasure x d n hn S hS
local notation "μ₂" => actualGG40NativeSeamMeasure x d n hn S anchor B
local notation "nu₁" => Measure.map (π₁) ((↑n : ENNReal)⁻¹ • (μ₁))
local notation "nu₂" => Measure.map (π₂) ((↑n : ENNReal)⁻¹ • (μ₂))
local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩

local notation "g₁" => P043IncomingPhysicalMetric.metric x d n hn S anchor B hS
local notation "A₁" => P043IncomingPhysicalAtlas.atlas x d n
local notation "L" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "smoothI" => P037IncomingShort.smoothManifold x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "ic" => fun _ : Unit => (L).toPartialDiffeomorph
local notation "Iρ" => fun (i : Unit) (z : Plane) => density4 ((g₁).tensor i z)

open Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.Classical
variable (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
local notation "VV" => InitialFibre x d S hS hAb anchor
local notation "JC" => assembleCap x d n S hS hAb anchor
local notation "deck₀" => deck x d n S hS hAb pos anchor
local notation "actC" => signedTransport x d S hS hAb anchor (deck₀)
local notation "χ₁" => fun k : ZMod n => zeta x ^ k.val
local notation "χ₀" => fun _ : ZMod n => (1 : ℂ)

local notation "Q₁" => root_read x d n S hS anchor hAb
local notation "Q₀" => axis_read x d n S hS anchor hAb
local notation "col" => root_column x d n S hS anchor hAb
local notation "Cout" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor B (deck₀) 0 (-0)
local notation "Cin" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B (deck₀) 0 (-0)
local notation "W₁" => fun t : ℝ => P043IncomingPhysicalWeight.weight x d n hn S anchor B t (-t)
local notation "W₂" => fun t : ℝ => P043OutgoingPhysical.weight x d n hn S anchor B hS t (-t)

local notation "R₁" => fun (i : Unit) => onFrame ((A₁).domain i) ((g₁).tensor i)
  ((g₁).symmetric i) ((g₁).positive i)
local notation "Γ₁" => P026LC.nativeLC (A₁) (g₁)

open NativePositiveWeights

local notation "B₁" => P043IncomingPhysicalChannel.coefficientLaws x d n hn S hS hAb anchor B (deck₀) 0 (-0)
local notation "H₁" => fun p : NN => height (Cin) (W₁) (π₁ p)

local notation "r₁" => endHeight x d

local instance : SigmaCompactSpace (ActualIncomingNativeCap x d) := sigma_in x d

set_option linter.style.haveILetI false
set_option maxHeartbeats 5000000

local notation "eᵢ" => entry_post x d B.gamma B.gamma_pos B.gamma_lt_width.le

open P037AuxiliaryGlobalMetric P037MetricGluing P037GlobalMetric P037OrientedCharts
open P037OrientedGeometry

theorem entry_straight :
    letI := c₁; letI := smoothI
    straight_end (ic) (R₁) (eᵢ) := by
  letI := c₁
  letI := smoothI
  let G := incomingTensor x d n hn S anchor B hS
  let g := Geometry.GG41.incomingNativeBoundaryTensor x d S hn
  refine ⟨G,g,?_,?_⟩
  · intro i z hz l k
    exact onFrame_metric _ _ ((g₁).symmetric i) ((g₁).positive i) z hz l k
  · exact real_post_metric (U:=shortTime B.gamma) (neg_lt_zero.mpr B.gamma_pos)
      (shortTailPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le)
      G g (shortTailPosting_source x d B.gamma B.gamma_pos B.gamma_lt_width.le)
      (incoming_tail_readback x d n hn S anchor B hS)

#print axioms entry_straight
end Knot036.Tail
end
