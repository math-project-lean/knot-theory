import P043N01CylinderChannels

import P053N12OriginalOutgoingCylinderChannel

import P043LocalPhysicalChannel
import P053N12OriginalEndReadback

/-! The actual outgoing physical cylinder channel. The original quotient
projection, physical product measure, raw-clock product metric, signed
GG26 fibre and constructed N01 weight are consumed by the unchanged I13
channel schema. The original-rate wrapper fixes S.delta and S.weight. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
open Set Function Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingCylinderChannel
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingBallNative001
open SourceActualIncomingGlobalMetric001 SourceActualIncomingMetricWindows001
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open P037ActualNative P037OriginalFlat P036OriginalTargetDensity
open P039OriginalChannelOperator P043N01
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩
local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩
local notation "C" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "D" => P043OutgoingCylinderAtlas.coverData x d n hn S hS anchor B
local notation "A" => P043OutgoingCylinderAtlas.atlas x d n hn S hS anchor B
local notation "g" => P043PhysicalCylinderMetric.Outgoing.metric x d n hn S hS anchor B
local notation "lam" => P043PhysicalCylinderProjection.Outgoing.measure x d n hn S anchor B

private theorem clock (p : OutgoingCylinder x d n) : ((D).projection p).2=p.2 := rfl

def weightedCore (delta mu : ℝ) :=
  weightedNormalizedCore (channel x d n hn S hS hAb anchor B D26 delta mu)
    (coefficientLaws x d n hn S hS hAb anchor B D26 delta mu)

theorem original_weight (delta mu : ℝ) (p : OutgoingCylinder x d n) :
    (channel x d n hn S hS hAb anchor B D26 delta mu).weight.val
      (P043PhysicalCylinderProjection.Outgoing.projection x d n p)=
      (P043N01CylinderChannels.Outgoing.weight x d n hn B.gamma delta mu).val p := rfl

/-- The original positive physical Hodge is literally copied in every
unchanged oriented cylinder chart, including the true branch axis. -/
theorem original_hodge (delta mu : ℝ) (i : P043OutgoingCylinderAtlas.ChartIndex x d n hn)
    (z : NativeE 4) (T : NativeAlternating 4 2 (InitialFibre x d S hS hAb anchor)) :
    (channel x d n hn S hS hAb anchor B D26 delta mu).hodge.star i z T=
      (P043N01CylinderChannels.Outgoing.channel x d n hn S hS hAb anchor B delta mu).hodge.star i.1 z T := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingCylinderChannel
