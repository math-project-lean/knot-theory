import EntryCylinderData036
import EntryGate036
import CylinderReady036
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
open P053 SourcePositiveMetricGram
open Manifold
open scoped Manifold
open P037IncomingShort P037Postings Geometry.GG26CanonicalFibre P036OriginalTargetDensity
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open P037SameWitness Knot036.Neck
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local notation "NN" => ActualIncomingNativeCap x d
local notation "π₁" => physicalProjection x d n
local notation "c₁" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "μ₁" => P037IncomingMeasure.nativeMeasure x d n hn S hS
local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩

local notation "g₁" => P043IncomingPhysicalMetric.metric x d n hn S anchor B hS
local notation "A₁" => P043IncomingPhysicalAtlas.atlas x d n
local notation "L" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "smoothI" => P037IncomingShort.smoothManifold x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "ic" => fun _ : Unit => (L).toPartialDiffeomorph
local notation "Iρ" => fun (i : Unit) (z : Plane) => density4 ((g₁).tensor i z)

open SC36P035 Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.Classical
variable (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
local notation "deck₀" => deck x d n S hS hAb pos anchor

local notation "Cin" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B (deck₀) 0 (-0)
local notation "W₁" => fun t : ℝ => P043IncomingPhysicalWeight.weight x d n hn S anchor B t (-t)

local notation "R₁" => fun (i : Unit) => onFrame ((A₁).domain i) ((g₁).tensor i)
  ((g₁).symmetric i) ((g₁).positive i)

open Knot036.NativeGraph NativePositiveWeights

local notation "H₁" => fun p : NN => height (Cin) (W₁) (π₁ p)

local notation "r₁" => endHeight x d

local instance : SigmaCompactSpace (ActualIncomingNativeCap x d) := sigma_in x d

set_option linter.style.haveILetI false
set_option maxHeartbeats 5000000

local notation "eᵢ" => entry_post x d B.gamma B.gamma_pos B.gamma_lt_width.le

open P037AuxiliaryGlobalMetric P037MetricGluing P037GlobalMetric P037OrientedCharts
open P037OrientedGeometry P043QuotientAtlasAllRefinement
theorem entry_gate_proved : entry_gate x d n hn S hS anchor B hAb pos := by
  letI := c₁
  letI := smoothI
  letI := sphere_connected
  letI : CompactSpace (↥UnitS3) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Plane) 1)

  letI := (radialHomeomorph x d).symm.t2Space
  letI := chart_finite (ic) (Iρ) (entry_positive x d n hn S hS anchor B) (μ₁) (entry_volume x d n hn S hS anchor B)
  letI := chart_positive (ic) (Iρ) (entry_positive x d n hn S hS anchor B) (μ₁) (entry_volume x d n hn S hS anchor B)

  exact cylinder_ready (ic) (Iρ) (R₁) (eᵢ) (r₁) (μ₁) (H₁)
    (entry_cylinder_data x d n hn S hS anchor B hAb pos)
#print axioms entry_gate_proved
end Knot036.Tail
end
