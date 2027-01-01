import P053E29OriginalIncomingCylinderAtlas
import P053N12OriginalPhysicalCylinderMeasure
import P053E29OriginalPhysicalCylinderMetric
import P053N12OriginalPhysicalCylinderWeight
import P053E29OriginalLocalPhysicalChannel
import P053N12OriginalEndRate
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
open P043N01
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

def weight (delta mu : ℝ) : NativePositiveWeights.BaseWeight A :=
  P043PhysicalCylinderWeight.weight (𝓡 3) C (incomingCylinderFiniteDiffeomorph n) D
    (clock x d n hn S anchor B) B.gamma delta mu

def channel (delta mu : ℝ) : OriginalNativeAnalyticChannel := by
  letI := P043PhysicalCylinderProjection.Incoming.measure_finite_on_compacts x d n hn S hS
  exact P043LocalPhysicalChannel.channel x d S hS hAb anchor D26 SphereTimeModel C
    (incomingCylinderFiniteDiffeomorph n) D g lam (weight x d n hn S anchor B delta mu)

def coefficientLaws (delta mu : ℝ) : NativeAdjointLaws
    (channel x d n hn S hS hAb anchor B D26 delta mu).atlas
    (channel x d n hn S hS hAb anchor B D26 delta mu).atlasLaws
    (channel x d n hn S hS hAb anchor B D26 delta mu).colour
    (channel x d n hn S hS hAb anchor B D26 delta mu).adjoint := by
  letI := P043PhysicalCylinderProjection.Incoming.measure_finite_on_compacts x d n hn S hS
  exact P043LocalPhysicalChannel.coefficientLaws x d S hS hAb anchor D26 SphereTimeModel C
    (incomingCylinderFiniteDiffeomorph n) D g lam (weight x d n hn S anchor B delta mu)

theorem original_projection (delta mu : ℝ) (i : P043IncomingCylinderAtlas.ChartIndex) (z : NativeE 4) :
    (channel x d n hn S hS hAb anchor B D26 delta mu).atlas.projection i z=
      P043PhysicalCylinderProjection.Incoming.projection n ((C i).symm z) := rfl

theorem original_measure (delta mu : ℝ) :
    (channel x d n hn S hS hAb anchor B D26 delta mu).measure=
      Measure.map (P043PhysicalCylinderProjection.Incoming.projection n)
        (P043N01CylinderChannels.Incoming.physicalNativeMeasure x d n hn S hS) :=
  (P043PhysicalCylinderProjection.Incoming.measure_pushforward x d n hn S hS).symm

theorem physical_weight (delta mu : ℝ) (p : UnitS3×ℝ) :
    (channel x d n hn S hS hAb anchor B D26 delta mu).weight.val p=
      signedCylinderValue B.gamma delta mu p.2 := rfl

theorem original_metric (delta mu : ℝ) (i : P043IncomingCylinderAtlas.ChartIndex)
    (z v w : NativeE 4) :
    (channel x d n hn S hS hAb anchor B D26 delta mu).metric.tensor i z v w=
      (P037ProductOriented.incomingCylinderMetric x d n hn S hS).tensor i.1 z v w := rfl

theorem original_signed_action (delta mu : ℝ) (i : P043IncomingCylinderAtlas.ChartIndex)
    (k : ZMod ((D).order i)) (v : InitialFibre x d S hS hAb anchor) :
    (channel x d n hn S hS hAb anchor B D26 delta mu).adjoint.deck i k v=
      signedTransport x d S hS hAb anchor D26 ((D).localIndex i k) v := rfl

variable {reducible : Bool→Prop}

/-- Pin the original phi admission and its exact original rate. -/
def originalChannel
    (_hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : ℝ) : OriginalNativeAnalyticChannel :=
  channel x d n hn S hS hAb anchor B D26
    (KnotHolonomy.P043OriginalWeight.effectiveRate (reducible:=reducible) (delta:=S.delta) false) mu

#print axioms channel
#print axioms original_measure
#print axioms original_metric
#print axioms original_signed_action
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingCylinderChannel
