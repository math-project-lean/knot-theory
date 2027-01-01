import LocalArrows036
import WindowPush036
import ChartVolume036
import RawVolume036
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
local notation "NN" => ActualIncomingNativeCap x d
local notation "π₁" => physicalProjection x d n
local notation "c₁" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "μ₁" => P037IncomingMeasure.nativeMeasure x d n hn S hS
local notation "nu₁" => Measure.map (π₁) ((↑n : ENNReal)⁻¹ • (μ₁))
local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩

local notation "g₁" => P043IncomingPhysicalMetric.metric x d n hn S anchor B hS
local notation "A₁" => P043IncomingPhysicalAtlas.atlas x d n
local notation "CS" => P037ActualNative.incomingMatchedCharts x d S anchor hn B
local notation "CV" => P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "gRaw" => P037IncomingMetric.nativeMetric x d n hn S anchor B hS
local notation "L" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le

theorem radial_native :
    Measure.map (radialHomeomorph x d).symm (metricVolume ((g₁).tensor ()) univ) =
      (μ₁) := by
  letI := c₁
  have h := P053E29Cap.nativeChart_measure x d S hS anchor hn B AuxiliaryComponent.incomingCap
  have he : ⇑(radialHomeomorph x d).symm = ⇑(L).symm := by
    funext z
    apply (L).injective
    exact ((radialHomeomorph x d).apply_symm_apply z).trans ((L).apply_symm_apply z).symm
  rw [he]
  k036_bind (radial_measure (CS) (CV) (gRaw) (μ₁) (L)) from_slots [h]

theorem in_measure (i : (A₁).Chart) :
    Measure.map ((A₁).projection i) (DeckPhysicalMeasure.chartMeasure (A₁) (g₁) i) =
      (nu₁).restrict ((A₁).projection i '' (A₁).domain i) := by
  cases i
  letI := c₁
  have hp : Continuous (π₁) :=
    (P043IncomingPhysicalProjection.projection_continuous n x d).comp (radialHomeomorph x d).continuous
  have h := fixed_projection_volume (μ₁) (radialHomeomorph x d) (π₁) hp
    (onto_in x d n) n hn ((g₁).tensor ()) (radial_native x d n hn S hS anchor B)
  have he : (fun z => (π₁) ((radialHomeomorph x d).symm z)) = (A₁).projection () := by
    funext z
    unfold P037IncomingGeometry.physicalProjection
    rw [Homeomorph.apply_symm_apply]
    rfl
  rw [he] at h
  k036_done h

variable (hAb : EndpointIndexContracts.AbelianBoundary S)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "D" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B D26 0 (-0)

theorem incoming_volume : chartVolume (D) := by
  intro i
  have hm : (D).measure = (nu₁) :=
    P043IncomingPhysicalChannel.original_measure x d n hn S hS hAb anchor B D26 0 (-0)
  exact (in_measure x d n hn S hS anchor B i).trans
    (congrArg (fun q : Measure NN => q.restrict ((A₁).projection i '' (A₁).domain i)) hm.symm)

theorem incoming_positive : positiveStar (D) := by
  intro i z _ t
  k036_done P039CalibratedHodge.starOperator_actual
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (InitialFibre x d S hS hAb anchor)
    ((g₁).tensor i z) t

#print axioms radial_native
#print axioms in_measure
#print axioms incoming_volume
#print axioms incoming_positive
end Knot036.Tail
end
