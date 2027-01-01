import P043N01CylinderChannels

import P053N12OriginalIncomingCylinderChannel

import P043LocalPhysicalChannel
import P053N12OriginalEndReadback

/-! The actual incoming physical cylinder channel. The original quotient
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingCylinderChannel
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
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩
local notation "C" => P043IncomingCylinderAtlas.charts n
local notation "D" => P043IncomingCylinderAtlas.coverData n x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "A" => P043IncomingCylinderAtlas.atlas n x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "g" => P043PhysicalCylinderMetric.Incoming.metric x d n hn S hS anchor B
local notation "lam" => P043PhysicalCylinderProjection.Incoming.measure x d n hn S hS

private theorem clock (p : IncomingCylinder) : ((D).projection p).2=p.2 := rfl

def weightedCore (delta mu : ℝ) :=
  weightedNormalizedCore (channel x d n hn S hS hAb anchor B D26 delta mu)
    (coefficientLaws x d n hn S hS hAb anchor B D26 delta mu)

theorem original_weight (delta mu : ℝ) (p : IncomingCylinder) :
    (channel x d n hn S hS hAb anchor B D26 delta mu).weight.val
      (P043PhysicalCylinderProjection.Incoming.projection n p)=
      (P043N01CylinderChannels.Incoming.weight B.gamma delta mu).val p := rfl

/-- The original positive physical Hodge is literally copied in every
unchanged oriented cylinder chart, including the true branch axis. -/
theorem original_hodge (delta mu : ℝ) (i : P043IncomingCylinderAtlas.ChartIndex)
    (z : NativeE 4) (T : NativeAlternating 4 2 (InitialFibre x d S hS hAb anchor)) :
    (channel x d n hn S hS hAb anchor B D26 delta mu).hodge.star i z T=
      (P043N01CylinderChannels.Incoming.channel x d n hn S hS hAb anchor B delta mu).hodge.star i.1 z T := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingCylinderChannel
