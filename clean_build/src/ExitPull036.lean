import ScalarBound036
import TwoSupport036
import GradientSquare036
import SmoothSplit036
import SixResidual036
import DiffMultiply036
import CapRetract036
import SectorLift036
import ExtendClosed036
import SigmaCap036
import ExitAct036
import Gather036
import SendTwo036
import TraceTerm036
import OneBasis036
import PatchContract036
import RetainedMassProduct
import ExitBook036
import RetainTargetInverse
import ReverseCapBound
import OutgoingZone
import OutgoingCentre
import FlatSlots
import RegularDual036
import RegularTest036
import NativeSlots036
import WatchingTarget036
import EntryVolume036
import ChannelLaws036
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
local notation "nc" => P043OutgoingPhysical.charts x d n hn S anchor B hS
local notation "sel" => P043OutgoingPhysical.ChartIndex x d n hn S anchor B hS

local notation "smoothO" => P037OutgoingAtlas.smoothManifold x d n hn S anchor B hS

open SC36P035 Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ProofContracts20261013.Classical
variable (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
local notation "VV" => InitialFibre x d S hS hAb anchor
local notation "deck₀" => deck x d n S hS hAb pos anchor

local notation "Cout" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor B (deck₀) 0 (-0)

local notation "R₂" => fun (i : sel) => onFrame ((A₂).domain i) ((g₂).tensor i)
  ((g₂).symmetric i) ((g₂).positive i)

theorem exit_projection (i : sel) (z : Plane) : letI := c₂
    (π₂) (((nc) i).symm z) = ((A₂).projection i z) := by
  rfl

theorem exit_pull {e : sel → Plane → ℝ} {c : ℝ}
    (hv : IntegralValue (Cout) e c) (q : OO → ℝ)
    : letI := c₂; ∀ (hq : ∀ i z, z ∈ ((nc) i).target → q (((nc) i).symm z) = e i z),
    Integrable q (μ₂) ∧ (∫ p, q p ∂(μ₂)) = (n:ℝ)*c := by
  letI := c₂
  letI := smoothO
  intro hq
  have hp : Continuous (π₂) := outgoingNativeToPhysical_continuous x d n hn
  have hm : (Cout).measure = (nu₂) :=
    P043OutgoingPhysical.original_measure x d n hn S hS hAb anchor B (deck₀) 0 (-0)
  have hh : ∀ p, ∃ i z, z ∈ ((nc) i).target ∧ (π₂) p = ((A₂).projection i z) ∧
      q p = e i z := by
    intro p
    obtain ⟨i,z,hz,rfl⟩ := chart_cases (nc) _ (exit_positive x d n hn S hS anchor B) p
    exact ⟨i,z,hz,exit_projection x d n hn S hS anchor B i z,hq i z hz⟩
  k036_bind (lift_integral (Cout) n hn (μ₂) (π₂)) from_slots [hp.measurable,hm,e,c,hv,q,hh]

theorem exit_source (i : sel) (z : Plane) (hz : z ∈ (A₂).domain i)
    (a : NativeOrdered 4 1 VV) :
    ‖sFrame (Cout) i z a‖ ^ 2 = ∑ j, ‖a ![frameVector ((R₂) i z) j]‖ ^ 2 := by
  have he := onFrame_basis _ _ ((g₂).symmetric i) ((g₂).positive i) z hz
  k036_bind (source_slot (Cout) i z) from_slots [hz,frameVector ((R₂) i z),he,a]

#print axioms exit_projection
#print axioms exit_pull
#print axioms exit_source
end Knot036.Tail
end
