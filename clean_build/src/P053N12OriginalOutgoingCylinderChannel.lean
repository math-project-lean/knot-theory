import P053E29OriginalOutgoingCylinderAtlas
import P053N12OriginalPhysicalCylinderMeasure
import P053E29OriginalPhysicalCylinderMetric
import P053N12OriginalPhysicalCylinderWeight
import P053E29OriginalLocalPhysicalChannel
import P053N12OriginalEndRate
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
open P043N01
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

def weight (delta mu : ℝ) : NativePositiveWeights.BaseWeight A :=
  P043PhysicalCylinderWeight.weight 𝓘(ℝ,BoundaryCoord) C (outgoingCylinderFiniteDiffeomorph x d n hn) D
    (clock x d n hn S hS anchor B) B.gamma delta mu

def channel (delta mu : ℝ) : OriginalNativeAnalyticChannel := by
  letI := P043PhysicalCylinderProjection.Outgoing.measure_finite_on_compacts x d n hn S anchor B
  exact P043LocalPhysicalChannel.channel x d S hS hAb anchor D26 OutgoingNativeProductModel C
    (outgoingCylinderFiniteDiffeomorph x d n hn) D g lam (weight x d n hn S hS anchor B delta mu)

def coefficientLaws (delta mu : ℝ) : NativeAdjointLaws
    (channel x d n hn S hS hAb anchor B D26 delta mu).atlas
    (channel x d n hn S hS hAb anchor B D26 delta mu).atlasLaws
    (channel x d n hn S hS hAb anchor B D26 delta mu).colour
    (channel x d n hn S hS hAb anchor B D26 delta mu).adjoint := by
  letI := P043PhysicalCylinderProjection.Outgoing.measure_finite_on_compacts x d n hn S anchor B
  exact P043LocalPhysicalChannel.coefficientLaws x d S hS hAb anchor D26 OutgoingNativeProductModel C
    (outgoingCylinderFiniteDiffeomorph x d n hn) D g lam (weight x d n hn S hS anchor B delta mu)

theorem original_projection (delta mu : ℝ) (i : P043OutgoingCylinderAtlas.ChartIndex x d n hn) (z : NativeE 4) :
    (channel x d n hn S hS hAb anchor B D26 delta mu).atlas.projection i z=
      P043PhysicalCylinderProjection.Outgoing.projection x d n ((C i).symm z) := rfl

theorem original_measure (delta mu : ℝ) :
    (channel x d n hn S hS hAb anchor B D26 delta mu).measure=
      Measure.map (P043PhysicalCylinderProjection.Outgoing.projection x d n)
        (P043N01CylinderChannels.Outgoing.physicalNativeMeasure x d n hn S anchor B) :=
  (P043PhysicalCylinderProjection.Outgoing.measure_pushforward x d n hn S anchor B).symm

theorem physical_weight (delta mu : ℝ) (p : UnitS3×ℝ) :
    (channel x d n hn S hS hAb anchor B D26 delta mu).weight.val p=
      signedCylinderValue B.gamma delta mu p.2 := rfl

theorem original_metric (delta mu : ℝ) (i : P043OutgoingCylinderAtlas.ChartIndex x d n hn)
    (z v w : NativeE 4) :
    (channel x d n hn S hS hAb anchor B D26 delta mu).metric.tensor i z v w=
      (P037ProductOriented.outgoingCylinderMetric x d n hn S anchor B).tensor i.1 z v w := rfl

theorem original_signed_action (delta mu : ℝ) (i : P043OutgoingCylinderAtlas.ChartIndex x d n hn)
    (k : ZMod ((D).order i)) (v : InitialFibre x d S hS hAb anchor) :
    (channel x d n hn S hS hAb anchor B D26 delta mu).adjoint.deck i k v=
      signedTransport x d S hS hAb anchor D26 ((D).localIndex i k) v := rfl

variable {reducible : Bool→Prop}

/-- Pin the original phi admission and its exact original rate. -/
def originalChannel
    (_hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : ℝ) : OriginalNativeAnalyticChannel :=
  channel x d n hn S hS hAb anchor B D26
    (KnotHolonomy.P043OriginalWeight.effectiveRate (reducible:=reducible) (delta:=S.delta) true) mu

#print axioms channel
#print axioms original_measure
#print axioms original_metric
#print axioms original_signed_action
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingCylinderChannel
