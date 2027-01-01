import P053N12OriginalOutgoingPhysicalChannel

import P043LocalPhysicalChannel
import P039ActualCapMeasure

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
open P036OriginalTargetDensity P039OriginalChannelOperator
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

def weightedCore (delta mu : ℝ) :=
  weightedNormalizedCore (channel x d n hn S hS hAb anchor B D26 delta mu)
    (coefficientLaws x d n hn S hS hAb anchor B D26 delta mu)

theorem original_measure (delta mu : ℝ) :
    (channel x d n hn S hS hAb anchor B D26 delta mu).measure=
      Measure.map (outgoingNativeToPhysical x d n hn)
        (P039ActualCapMeasure.Outgoing.physicalNativeMeasure x d n hn S anchor B) :=
  (P039ActualCapMeasure.Outgoing.physicalNativeMeasure_pushforward x d n hn S anchor B).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingPhysical
