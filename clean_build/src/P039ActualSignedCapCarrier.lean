import P039ActualCapChannel
import P039FlatSignedSource

/-! The ORIGINAL globally signed source on each actual cap, realized as
its exact closed subspace of the unchanged I13 channel. The full original
I02 form, 1/n native measure, finite action and physical weight are retained.
This module never equates the ambient source with its signed subspace. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
open Lean Elab Command
open Set Function MeasureTheory Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P039ActualSignedCapSource
open P037OriginalFlat P037ActualNative P037NativeAtlas P039FlatSignedSource
open P036OriginalTargetDensity NativeSobolevCompletion
open P037IncomingAuxiliary
open Geometry Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)


namespace Incoming
local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩


/-- Exactly the existing P037 globally signed full rank-one core. -/
abbrev Core
    (x0 : TargetSpectralPoint) (d0 : SourceWorkingDisk x0) (n0 : ℕ) (hn0 : 0<n0)
    (S0 : ASDSetup.Raw.{u} d0.disk n0 x0.omega) [NeZero n0]
    (hS0 : S0.GeometryConditions) (hAb0 : AbelianBoundary S0) (anchor0 : Circle)
    (B0 : GG41OriginalSelection x0 d0 n0 S0 hn0 anchor0)
    (data26 : GG26Data x0 d0 S0 hS0 hAb0 anchor0) : Type u := by
  letI := P037IncomingShort.chartedSpace x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le
  letI := P037IncomingShort.smoothManifold x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le
  exact ↥(SignedCore x0 d0 S0 hS0 hAb0 anchor0 data26 (𝓡 4) (P037OrientedGeometry.charts (𝓡 4) (P037IncomingCalibration.charts x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le) (P037IncomingOriented.calibration x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le)) (P037OrientedGeometry.charts_cover (𝓡 4) (P037IncomingCalibration.charts x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le) (P037IncomingOriented.calibration x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le) (P037IncomingShort.charts_cover x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le)) (P037IncomingGeometry.shortFiniteDiffeomorph x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le n0))


def coreInclusion
    (x0 : TargetSpectralPoint) (d0 : SourceWorkingDisk x0) (n0 : ℕ) (hn0 : 0<n0)
    (S0 : ASDSetup.Raw.{u} d0.disk n0 x0.omega) [NeZero n0]
    (hS0 : S0.GeometryConditions) (hAb0 : AbelianBoundary S0) (anchor0 : Circle)
    (B0 : GG41OriginalSelection x0 d0 n0 S0 hn0 anchor0)
    (data26 : GG26Data x0 d0 S0 hS0 hAb0 anchor0) (delta : ℝ) : Core x0 d0 n0 hn0 S0 hS0 hAb0 anchor0 B0 data26 →ₗ[ℝ]
    (P039ActualCapChannel.Incoming.channel x0 d0 n0 hn0 S0 hS0 hAb0 anchor0 B0 delta).SourceCore := by
  letI := P037IncomingShort.chartedSpace x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le
  letI := P037IncomingShort.smoothManifold x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le
  exact signedInclusion x0 d0 S0 hS0 hAb0 anchor0 data26 (𝓡 4) (P037OrientedGeometry.charts (𝓡 4) (P037IncomingCalibration.charts x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le) (P037IncomingOriented.calibration x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le)) (P037OrientedGeometry.charts_cover (𝓡 4) (P037IncomingCalibration.charts x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le) (P037IncomingOriented.calibration x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le) (P037IncomingShort.charts_cover x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le)) (P037IncomingGeometry.shortFiniteDiffeomorph x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le n0)


/-- Exact pullback of the original all-order I02 finite-jet form. -/
abbrev form
    (x0 : TargetSpectralPoint) (d0 : SourceWorkingDisk x0) (n0 : ℕ) (hn0 : 0<n0)
    (S0 : ASDSetup.Raw.{u} d0.disk n0 x0.omega) [NeZero n0]
    (hS0 : S0.GeometryConditions) (hAb0 : AbelianBoundary S0) (anchor0 : Circle)
    (B0 : GG41OriginalSelection x0 d0 n0 S0 hn0 anchor0)
    (data26 : GG26Data x0 d0 S0 hS0 hAb0 anchor0) (k : ℕ) : PreInnerProductSpace.Core ℝ (Core x0 d0 n0 hn0 S0 hS0 hAb0 anchor0 B0 data26) := by
  letI := P037IncomingShort.chartedSpace x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le
  letI := P037IncomingShort.smoothManifold x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le
  letI := P039ActualCapMeasure.Incoming.physicalNativeMeasure_finite x0 d0 n0 hn0 S0 hS0 anchor0 B0
  exact signedForm x0 d0 S0 hS0 hAb0 anchor0 data26 (𝓡 4) (P037OrientedGeometry.charts (𝓡 4) (P037IncomingCalibration.charts x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le) (P037IncomingOriented.calibration x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le)) (P037OrientedGeometry.charts_cover (𝓡 4) (P037IncomingCalibration.charts x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le) (P037IncomingOriented.calibration x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le) (P037IncomingShort.charts_cover x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le)) (P037IncomingGeometry.shortFiniteDiffeomorph x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le n0) (P037IncomingOriented.laws x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le) (P037IncomingOriented.nativeMetric x0 d0 n0 hn0 S0 anchor0 B0 hS0) (P039ActualCapMeasure.Incoming.physicalNativeMeasure x0 d0 n0 hn0 S0 hS0) k


/-- The original signed closure inside the SAME actual physical H^k. -/
def source
    (x0 : TargetSpectralPoint) (d0 : SourceWorkingDisk x0) (n0 : ℕ) (hn0 : 0<n0)
    (S0 : ASDSetup.Raw.{u} d0.disk n0 x0.omega) [NeZero n0]
    (hS0 : S0.GeometryConditions) (hAb0 : AbelianBoundary S0) (anchor0 : Circle)
    (B0 : GG41OriginalSelection x0 d0 n0 S0 hn0 anchor0)
    (data26 : GG26Data x0 d0 S0 hS0 hAb0 anchor0) (delta : ℝ) (k : ℕ) : Submodule ℝ
    ((P039ActualCapChannel.Incoming.channel x0 d0 n0 hn0 S0 hS0 hAb0 anchor0 B0 delta).SourceSpace k) := by
  letI := P037IncomingShort.chartedSpace x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le
  letI := P037IncomingShort.smoothManifold x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le
  letI := P039ActualCapMeasure.Incoming.physicalNativeMeasure_finite x0 d0 n0 hn0 S0 hS0 anchor0 B0
  exact SignedSource x0 d0 S0 hS0 hAb0 anchor0 data26 (𝓡 4) (P037OrientedGeometry.charts (𝓡 4) (P037IncomingCalibration.charts x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le) (P037IncomingOriented.calibration x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le)) (P037OrientedGeometry.charts_cover (𝓡 4) (P037IncomingCalibration.charts x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le) (P037IncomingOriented.calibration x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le) (P037IncomingShort.charts_cover x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le)) (P037IncomingGeometry.shortFiniteDiffeomorph x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le n0) (P037IncomingOriented.laws x0 d0 B0.gamma B0.gamma_pos B0.gamma_lt_width.le) (P037IncomingOriented.nativeMetric x0 d0 n0 hn0 S0 anchor0 B0 hS0) (P039ActualCapMeasure.Incoming.physicalNativeMeasure x0 d0 n0 hn0 S0 hS0) (P039ActualCapWeights.Incoming.weight x0 d0 n0 hn0 S0 anchor0 B0 delta) k


#print axioms Core
#print axioms coreInclusion
#print axioms form
#print axioms source
end Incoming

namespace Outgoing
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : MeasurableSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := borel _
local instance : BorelSpace (ActualOutgoingAuxiliaryNativeCap x d n hn) := ⟨rfl⟩


/-- Exactly the existing P037 globally signed full rank-one core. -/
abbrev Core
    (x0 : TargetSpectralPoint) (d0 : SourceWorkingDisk x0) (n0 : ℕ) (hn0 : 0<n0)
    (S0 : ASDSetup.Raw.{u} d0.disk n0 x0.omega) [NeZero n0]
    (hS0 : S0.GeometryConditions) (hAb0 : AbelianBoundary S0) (anchor0 : Circle)
    (B0 : GG41OriginalSelection x0 d0 n0 S0 hn0 anchor0)
    (data26 : GG26Data x0 d0 S0 hS0 hAb0 anchor0) : Type u := by
  letI := P037OutgoingAtlas.chartedSpace x0 d0 n0 hn0 S0 anchor0 B0
  letI := P037OutgoingAtlas.smoothManifold x0 d0 n0 hn0 S0 anchor0 B0 hS0
  exact ↥(SignedCore x0 d0 S0 hS0 hAb0 anchor0 data26 (𝓡 4) (P037OrientedGeometry.charts (𝓡 4) (P037OutgoingCalibration.actualCharts x0 d0 n0 hn0 S0 anchor0 B0 hS0) (P037OutgoingCalibration.calibration x0 d0 n0 hn0 S0 anchor0 B0 hS0)) (P037OrientedGeometry.charts_cover (𝓡 4) (P037OutgoingCalibration.actualCharts x0 d0 n0 hn0 S0 anchor0 B0 hS0) (P037OutgoingCalibration.calibration x0 d0 n0 hn0 S0 anchor0 B0 hS0) (P037OutgoingAtlas.charts_cover x0 d0 n0 hn0 S0 anchor0 B0)) (P037ActualNative.outgoingCapFiniteDiffeomorph x0 d0 S0 hS0 anchor0 hn0 B0))


def coreInclusion
    (x0 : TargetSpectralPoint) (d0 : SourceWorkingDisk x0) (n0 : ℕ) (hn0 : 0<n0)
    (S0 : ASDSetup.Raw.{u} d0.disk n0 x0.omega) [NeZero n0]
    (hS0 : S0.GeometryConditions) (hAb0 : AbelianBoundary S0) (anchor0 : Circle)
    (B0 : GG41OriginalSelection x0 d0 n0 S0 hn0 anchor0)
    (data26 : GG26Data x0 d0 S0 hS0 hAb0 anchor0) (delta : ℝ) : Core x0 d0 n0 hn0 S0 hS0 hAb0 anchor0 B0 data26 →ₗ[ℝ]
    (P039ActualCapChannel.Outgoing.channel x0 d0 n0 hn0 S0 hS0 hAb0 anchor0 B0 delta).SourceCore := by
  letI := P037OutgoingAtlas.chartedSpace x0 d0 n0 hn0 S0 anchor0 B0
  letI := P037OutgoingAtlas.smoothManifold x0 d0 n0 hn0 S0 anchor0 B0 hS0
  exact signedInclusion x0 d0 S0 hS0 hAb0 anchor0 data26 (𝓡 4) (P037OrientedGeometry.charts (𝓡 4) (P037OutgoingCalibration.actualCharts x0 d0 n0 hn0 S0 anchor0 B0 hS0) (P037OutgoingCalibration.calibration x0 d0 n0 hn0 S0 anchor0 B0 hS0)) (P037OrientedGeometry.charts_cover (𝓡 4) (P037OutgoingCalibration.actualCharts x0 d0 n0 hn0 S0 anchor0 B0 hS0) (P037OutgoingCalibration.calibration x0 d0 n0 hn0 S0 anchor0 B0 hS0) (P037OutgoingAtlas.charts_cover x0 d0 n0 hn0 S0 anchor0 B0)) (P037ActualNative.outgoingCapFiniteDiffeomorph x0 d0 S0 hS0 anchor0 hn0 B0)


/-- Exact pullback of the original all-order I02 finite-jet form. -/
abbrev form
    (x0 : TargetSpectralPoint) (d0 : SourceWorkingDisk x0) (n0 : ℕ) (hn0 : 0<n0)
    (S0 : ASDSetup.Raw.{u} d0.disk n0 x0.omega) [NeZero n0]
    (hS0 : S0.GeometryConditions) (hAb0 : AbelianBoundary S0) (anchor0 : Circle)
    (B0 : GG41OriginalSelection x0 d0 n0 S0 hn0 anchor0)
    (data26 : GG26Data x0 d0 S0 hS0 hAb0 anchor0) (k : ℕ) : PreInnerProductSpace.Core ℝ (Core x0 d0 n0 hn0 S0 hS0 hAb0 anchor0 B0 data26) := by
  letI := P037OutgoingAtlas.chartedSpace x0 d0 n0 hn0 S0 anchor0 B0
  letI := P037OutgoingAtlas.smoothManifold x0 d0 n0 hn0 S0 anchor0 B0 hS0
  letI := P039ActualCapMeasure.Outgoing.physicalNativeMeasure_finite x0 d0 n0 hn0 S0 anchor0 B0
  exact signedForm x0 d0 S0 hS0 hAb0 anchor0 data26 (𝓡 4) (P037OrientedGeometry.charts (𝓡 4) (P037OutgoingCalibration.actualCharts x0 d0 n0 hn0 S0 anchor0 B0 hS0) (P037OutgoingCalibration.calibration x0 d0 n0 hn0 S0 anchor0 B0 hS0)) (P037OrientedGeometry.charts_cover (𝓡 4) (P037OutgoingCalibration.actualCharts x0 d0 n0 hn0 S0 anchor0 B0 hS0) (P037OutgoingCalibration.calibration x0 d0 n0 hn0 S0 anchor0 B0 hS0) (P037OutgoingAtlas.charts_cover x0 d0 n0 hn0 S0 anchor0 B0)) (P037ActualNative.outgoingCapFiniteDiffeomorph x0 d0 S0 hS0 anchor0 hn0 B0) (P037OutgoingOriented.laws x0 d0 n0 hn0 S0 anchor0 B0 hS0) (P037OutgoingOriented.nativeMetric x0 d0 n0 hn0 S0 anchor0 B0 hS0) (P039ActualCapMeasure.Outgoing.physicalNativeMeasure x0 d0 n0 hn0 S0 anchor0 B0) k


/-- The original signed closure inside the SAME actual physical H^k. -/
def source
    (x0 : TargetSpectralPoint) (d0 : SourceWorkingDisk x0) (n0 : ℕ) (hn0 : 0<n0)
    (S0 : ASDSetup.Raw.{u} d0.disk n0 x0.omega) [NeZero n0]
    (hS0 : S0.GeometryConditions) (hAb0 : AbelianBoundary S0) (anchor0 : Circle)
    (B0 : GG41OriginalSelection x0 d0 n0 S0 hn0 anchor0)
    (data26 : GG26Data x0 d0 S0 hS0 hAb0 anchor0) (delta : ℝ) (k : ℕ) : Submodule ℝ
    ((P039ActualCapChannel.Outgoing.channel x0 d0 n0 hn0 S0 hS0 hAb0 anchor0 B0 delta).SourceSpace k) := by
  letI := P037OutgoingAtlas.chartedSpace x0 d0 n0 hn0 S0 anchor0 B0
  letI := P037OutgoingAtlas.smoothManifold x0 d0 n0 hn0 S0 anchor0 B0 hS0
  letI := P039ActualCapMeasure.Outgoing.physicalNativeMeasure_finite x0 d0 n0 hn0 S0 anchor0 B0
  exact SignedSource x0 d0 S0 hS0 hAb0 anchor0 data26 (𝓡 4) (P037OrientedGeometry.charts (𝓡 4) (P037OutgoingCalibration.actualCharts x0 d0 n0 hn0 S0 anchor0 B0 hS0) (P037OutgoingCalibration.calibration x0 d0 n0 hn0 S0 anchor0 B0 hS0)) (P037OrientedGeometry.charts_cover (𝓡 4) (P037OutgoingCalibration.actualCharts x0 d0 n0 hn0 S0 anchor0 B0 hS0) (P037OutgoingCalibration.calibration x0 d0 n0 hn0 S0 anchor0 B0 hS0) (P037OutgoingAtlas.charts_cover x0 d0 n0 hn0 S0 anchor0 B0)) (P037ActualNative.outgoingCapFiniteDiffeomorph x0 d0 S0 hS0 anchor0 hn0 B0) (P037OutgoingOriented.laws x0 d0 n0 hn0 S0 anchor0 B0 hS0) (P037OutgoingOriented.nativeMetric x0 d0 n0 hn0 S0 anchor0 B0 hS0) (P039ActualCapMeasure.Outgoing.physicalNativeMeasure x0 d0 n0 hn0 S0 anchor0 B0) (P039ActualCapWeights.Outgoing.weight x0 d0 n0 hn0 S0 hS0 anchor0 B0 delta) k


#print axioms Core
#print axioms coreInclusion
#print axioms form
#print axioms source
end Outgoing

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P039ActualSignedCapSource
