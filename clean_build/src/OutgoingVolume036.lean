import LocalArrows036
import WindowPush036
import ChartVolume036
import OutgoingNativeVolume036
import OutgoingMassRead
import RetainedMassRead
import AddedWeight
import OutgoingWindow
import NeckPieces
import PhysicalSlots
import ClosedTargetValues
import FlatClosedTargetValues036
import OutputRoundtrip
import SelectedKeys
import OrdinaryReverse
import CylinderToNativeCap
import CapVanishing
import CapGapOutside
import JetGap
import GlobalTargetBack
import IncomingScatter
import OutgoingScatter
import PostedDualRead
import SlotSymbol
import CutBySlots
import RawProjection
import ActualRegular036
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
local notation "OO" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "π₂" => outgoingNativeToPhysical x d n hn
local notation "c₂" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "μ₂" => actualGG40NativeSeamMeasure x d n hn S anchor B
local notation "nu₂" => Measure.map (π₂) ((↑n : ENNReal)⁻¹ • (μ₂))
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) :=
  outgoingAuxiliary_hausdorff x d
local instance : MeasurableSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := ⟨rfl⟩
local instance : MeasurableSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryPhysicalCap x d) := ⟨rfl⟩

local notation "g₂" => P043OutgoingPhysical.metric x d n hn S anchor B hS
local notation "A₂" => P043OutgoingPhysical.atlas x d n hn S anchor B hS
local notation "F" => outgoingCapFiniteDiffeomorph x d S hS anchor hn B
local notation "oc" => P043OutgoingPhysical.oldCharts x d n hn S anchor B hS
local notation "nc" => P043OutgoingPhysical.charts x d n hn S anchor B hS
local notation "D₂" => P043OutgoingPhysical.coverData x d n hn S anchor B hS
local notation "a0" => P043OutgoingPhysical.base_zero x d n hn S anchor B hS
local notation "a1" => P043OutgoingPhysical.base_add x d n hn S anchor B hS
local notation "ad" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor B hS
local notation "sel" => P043OutgoingPhysical.ChartIndex x d n hn S anchor B hS

theorem out_free (k : ZMod n) (hk : k ≠ 0) (V : Set OO) (ho : IsOpen V) :
    letI := c₂
    (∀ q ∈ V, (F) k q = q) → V = ∅ := by
  letI := c₂
  intro hh
  apply free_cap x d n hn k hk V ho
  exact fun q hq => (P043OutgoingPhysical.base_value x d n hn S anchor B hS k q).symm.trans (hh q hq)

theorem out_window (p : sel) :
    letI := c₂
    Measure.map (π₂) ((↑((D₂).order p) : ENNReal)⁻¹ • (μ₂).restrict ((nc) p).source) =
      (nu₂).restrict ((π₂) '' ((nc) p).source) := by
  letI := c₂
  have h : ∀ k : ZMod n, MeasurePreserving ((F) k) (μ₂) (μ₂) :=
    P053CapDeckMeasure.outgoing_cap_measurePreserving x d n hn S anchor B hS
  rw [show ((nc) p).source =
    (P043QuotientAtlasAllRefinement.window 𝓘(ℝ,Plane) (oc) (F) (a0) (a1) (ad) p).domain from
    P043QuotientAtlasAllRefinement.charts_source 𝓘(ℝ,Plane) (oc) (F) (a0) (a1) (ad) p]
  k036_done window_push (fun k => ((F) k).toHomeomorph) (a0) (a1) (π₂)
    (outgoingNativeToPhysical_continuous x d n hn) (P043OutgoingPhysical.physical_projection_open x d n hn)
    (P043OutgoingPhysical.projection_base_fibres x d n hn S anchor B hS)
    (μ₂) h (out_free x d n hn S hS anchor B) p.2.val ((ad) p.2.val)
    ((oc) p.1).source ((oc) p.1).open_source p.2.property

theorem out_measure (p : sel) :
    Measure.map ((A₂).projection p) (DeckPhysicalMeasure.chartMeasure (A₂) (g₂) p) =
      (nu₂).restrict ((A₂).projection p '' (A₂).domain p) := by
  letI := c₂
  k036_done volume_push ((nc) p).toOpenPartialHomeomorph (π₂)
    (outgoingNativeToPhysical_continuous x d n hn) (μ₂) (nu₂) ((D₂).order p)
    ((D₂).order_pos p) ((g₂).tensor p)
    (outgoing_native x d n hn S hS anchor B p) (out_window x d n hn S hS anchor B p)

variable (hAb : EndpointIndexContracts.AbelianBoundary S)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "D" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor B D26 0 (-0)

theorem outgoing_volume : chartVolume (D) := by
  intro p
  have hm : (D).measure = (nu₂) :=
    P043OutgoingPhysical.original_measure x d n hn S hS hAb anchor B D26 0 (-0)
  exact (out_measure x d n hn S hS anchor B p).trans
    (congrArg (fun q : Measure (ActualOutgoingAuxiliaryPhysicalCap x d) =>
      q.restrict ((A₂).projection p '' (A₂).domain p)) hm.symm)

theorem outgoing_positive : positiveStar (D) := by
  intro i z _ t
  k036_done P039CalibratedHodge.starOperator_actual
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (InitialFibre x d S hS hAb anchor)
    ((g₂).tensor i z) t

#print axioms out_free
#print axioms out_window
#print axioms out_measure
#print axioms outgoing_volume
#print axioms outgoing_positive
end Knot036.Tail
end
