import P053E29OriginalOutgoingPhysicalMetric
import P053N12OriginalOutgoingPhysicalWeight
import P053E29OriginalLocalPhysicalChannel
import P053E29AuxiliaryGeometry
/-! The original outgoing cap as an intrinsic finite-equivariant native
analytic channel. Metric, degree-normalized physical measure, scalar and
signed adjoint are all exact readbacks of the retained original data. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 160000
set_option maxRecDepth 8192
open Set Function MeasureTheory Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingPhysical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary Geometry.GG25Canonical Geometry.GG41Original
open Geometry.GG26CanonicalFibre P037OriginalFlat P037ActualNative
open P036OriginalTargetDensity
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "X" => ActualOutgoingAuxiliaryPhysicalCap x d
local notation "F" => outgoingCapFiniteDiffeomorph x d S hS anchor hn B
local notation "C" => charts x d n hn S anchor B hS
local notation "D" => coverData x d n hn S anchor B hS
local notation "g" => metric x d n hn S anchor B hS
local notation "nu" => actualGG40PhysicalSeamMeasure x d n hn S anchor B
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space X := outgoingAuxiliary_hausdorff x d
local instance : MeasurableSpace N := borel _
local instance : BorelSpace N := ⟨rfl⟩
local instance : MeasurableSpace X := borel _
local instance : BorelSpace X := ⟨rfl⟩

def channel (delta mu : ℝ) : OriginalNativeAnalyticChannel := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  letI : IsFiniteMeasureOnCompacts nu :=
    ⟨fun K hK => actualGG40PhysicalSeamMeasure_compact_finite x d n hn S anchor B K hK⟩
  exact P043LocalPhysicalChannel.channel x d S hS hAb anchor D26 (𝓡 4) C F D g nu
    (weight x d n hn S anchor B hS delta mu)

def coefficientLaws (delta mu : ℝ) : NativeAdjointLaws
    (channel x d n hn S hS hAb anchor B D26 delta mu).atlas
    (channel x d n hn S hS hAb anchor B D26 delta mu).atlasLaws
    (channel x d n hn S hS hAb anchor B D26 delta mu).colour
    (channel x d n hn S hS hAb anchor B D26 delta mu).adjoint := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  letI : IsFiniteMeasureOnCompacts nu :=
    ⟨fun K hK => actualGG40PhysicalSeamMeasure_compact_finite x d n hn S anchor B K hK⟩
  exact P043LocalPhysicalChannel.coefficientLaws x d S hS hAb anchor D26 (𝓡 4) C F D g nu
    (weight x d n hn S anchor B hS delta mu)

theorem original_weight (delta mu : ℝ) (p : N) :
    (channel x d n hn S hS hAb anchor B D26 delta mu).weight.val
      (outgoingNativeToPhysical x d n hn p)=
      P043N01CapWeights.Outgoing.value x d n hn S hS anchor B delta mu p :=
  weight_original_readback x d n hn S anchor B hS delta mu p

#print axioms channel
#print axioms coefficientLaws
#print axioms original_weight
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingPhysical
