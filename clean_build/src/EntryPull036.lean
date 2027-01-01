import ScalarBound036
import TwoSupport036
import GradientSquare036
import SmoothSplit036
import SixResidual036
import DiffMultiply036
import CapRetract036
import SectorLift036
import FlatGather036
import ExtendClosed036
import SigmaCap036
import ExitAct036
import Gather036
import SendTwo036
import TraceTerm036
import OneBasis036
import PatchContract036
import RetainedMassProduct
import RetainTargetInverse
import ReverseCapBound
import OutgoingZone
import OutgoingCentre
import FlatSlots
import RegularDual036
import RegularTest036
import NativeSlots036
import WatchingTarget036
import ChannelLaws036
import EntryBook036
import LiftIntegral036
import PairTest036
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
local notation "L" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "smoothI" => P037IncomingShort.smoothManifold x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "ic" => fun _ : Unit => (L).toPartialDiffeomorph

open SC36P035 Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.Classical
variable (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
local notation "VV" => InitialFibre x d S hS hAb anchor
local notation "deck₀" => deck x d n S hS hAb pos anchor

local notation "Cin" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B (deck₀) 0 (-0)

local notation "R₁" => fun (i : Unit) => onFrame ((A₁).domain i) ((g₁).tensor i)
  ((g₁).symmetric i) ((g₁).positive i)

theorem entry_projection (i : Unit) (z : Plane) : letI := c₁
    (π₁) (((ic) i).symm z) = ((A₁).projection i z) := by
  letI := c₁
  cases i
  unfold P037IncomingGeometry.physicalProjection
  have he : (radialHomeomorph x d) ((L).symm z) = z := (L).apply_symm_apply z
  rw [show ((ic) ()).symm z = (L).symm z from rfl,he]
  rfl

theorem entry_pull {e : Unit → Plane → ℝ} {c : ℝ}
    (hv : IntegralValue (Cin) e c) (q : NN → ℝ)
    : letI := c₁; ∀ (hq : ∀ i z, z ∈ ((ic) i).target → q (((ic) i).symm z) = e i z),
    Integrable q (μ₁) ∧ (∫ p, q p ∂(μ₁)) = (n:ℝ)*c := by
  letI := c₁
  letI := smoothI
  intro hq
  have hp : Continuous (π₁) := (P043IncomingPhysicalProjection.projection_continuous n x d).comp (radialHomeomorph x d).continuous
  have hm : (Cin).measure = (nu₁) :=
    P043IncomingPhysicalChannel.original_measure x d n hn S hS hAb anchor B (deck₀) 0 (-0)
  have hh : ∀ p, ∃ i z, z ∈ ((ic) i).target ∧ (π₁) p = ((A₁).projection i z) ∧
      q p = e i z := by
    intro p
    obtain ⟨i,z,hz,rfl⟩ := chart_cases (ic) _ (entry_positive x d n hn S hS anchor B) p
    exact ⟨i,z,hz,entry_projection x d n hn S anchor B i z,hq i z hz⟩
  k036_bind (lift_integral (Cin) n hn (μ₁) (π₁)) from_slots [hp.measurable,hm,e,c,hv,q,hh]

theorem entry_source (i : Unit) (z : Plane) (hz : z ∈ (A₁).domain i)
    (a : NativeOrdered 4 1 VV) :
    ‖sFrame (Cin) i z a‖ ^ 2 = ∑ j, ‖a ![frameVector ((R₁) i z) j]‖ ^ 2 := by
  have he := onFrame_basis _ _ ((g₁).symmetric i) ((g₁).positive i) z hz
  k036_bind (source_slot (Cin) i z) from_slots [hz,frameVector ((R₁) i z),he,a]

#print axioms entry_projection
#print axioms entry_pull
#print axioms entry_source
end Knot036.Tail
end
