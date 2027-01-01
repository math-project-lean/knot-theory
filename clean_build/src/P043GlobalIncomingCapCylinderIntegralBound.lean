import P043GlobalIncomingCapCylinderPointBound

/-! Forward genuine scalar/SD2 maps on the unchanged original positive
cap/cylinder covers. The actual chart isometries are constructed on the
full short-tail domain; no geometric or Hodge premise is supplied by a
caller. The physical quotient wrappers are a separate exact type step. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCapCylinderNativeBound
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity SourceCapFilledHausdorff
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037ActualNative P037OriginalFlat P039FlatSignedSource
open P037IncomingGeometry P037IncomingAuxiliary P037IncomingShort
open P043RotationPartialCopy P043RotationPhysicalCutoff
open P043CoreCapCylinderPositiveMetric P043GlobalPartialCopyPointEnergy
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary

open P043GlobalOrderedChannelEnergy P043NativeTensorAlgebra NativeFiniteJets
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

namespace Incoming
local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "RawCharts" => P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C" => P037OrientedGeometry.charts (𝓡 4) RawCharts cal
local notation "cv" => P037OrientedGeometry.charts_cover (𝓡 4) RawCharts cal
  (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le)
local notation "D" => P043IncomingCylinderAtlas.oldCharts
local notation "dcv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor B
local notation "gin" => P037IncomingOriented.nativeMetric x d n hn S anchor B hS
local notation "gout" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "fN" => P043RotationIncomingCapCutoff.f x d n S hn anchor B
local notation "fZ" => fIncoming x d n S hn anchor B
local notation "hfN" => P043CoreCapCylinderSupport.Incoming.cap_f_support x d n S hn anchor B
local notation "hfZ" => P043CoreCapCylinderSupport.Incoming.cylinder_f_support x d n S hn anchor B

local instance incomingIntegralBoundaryMeasurable : MeasurableSpace IncomingBoundary := borel _
local instance incomingIntegralBoundaryBorel : BorelSpace IncomingBoundary := ⟨rfl⟩
local instance incomingIntegralCapMeasurable : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance incomingIntegralCapBorel : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩
variable (capDelta capMu cylinderDelta cylinderMu : ℝ)
local notation "OCap" => P043N01CapWeights.Incoming.channel x d n hn S hS hAb anchor B capDelta capMu
local notation "OCyl" => P043N01CylinderChannels.Incoming.channel x d n hn S hS hAb anchor B cylinderDelta cylinderMu
local notation "forward" => P043CoreCapCylinderIncoming.toCylinder x d n S hn hS hAb anchor B
local notation "backward" => P043CoreCapCylinderIncoming.toCap x d n S hn hS hAb anchor B
local notation "A" => P037NativeAtlas.ofDiffeomorphicCover (𝓡 4) C cv
local notation "Z" => P037NativeAtlas.ofDiffeomorphicCover SphereTimeModel D dcv

theorem forward_integral_bound (q m : ℕ) :
    letI := CS
    ∃C0 : ℝ,0≤C0 ∧ ∀s : P043CoreCapCylinderIncoming.CapCore x d n S hn hS hAb anchor B q,
      (∫p,energy OCyl q m (forward q s) p ∂(OCyl).measure)≤
        C0^2*(∫p,energy OCap q m s p ∂(OCap).measure) := by
  letI := CS
  obtain ⟨B0,hB0,hb⟩ := P043CapCutoffCovariantBounds.Incoming.bounds x d n hn S hS anchor B m
  refine ⟨multiplierBudget 4 q m B0,multiplierBudget_nonneg 4 q m hB0,?_⟩
  intro s
  exact P043GlobalPartialMeasureIntegration.integral_bound F (OCap).measure (OCyl).measure (F).source (F).target
    (F).open_source.measurableSet
    ((F).toOpenPartialHomeomorph.continuousOn.aemeasurable (F).open_source.measurableSet)
    (P043CoreCapCylinderMeasure.Incoming.toCap_map x d n hn S hS anchor B)
    (energy OCap q m s) (energy OCyl q m (forward q s))
    (energy_integrable OCap q m s) (energy_integrable OCyl q m (forward q s))
    (energy_nonneg OCap q m s)
    (forward_zero x d n hn S hS hAb anchor B cylinderDelta cylinderMu q m s)
    (multiplierBudget 4 q m B0)
    (forward_point x d n hn S hS hAb anchor B capDelta capMu cylinderDelta cylinderMu q m s B0 hB0
      (fun k hk i z hz=>(hb k hk i z hz).1))

theorem inverse_integral_bound (q m : ℕ) :
    letI := CS
    ∃C0 : ℝ,0≤C0 ∧ ∀s : P043CoreCapCylinderIncoming.CylinderCore x d n S hS hAb anchor q,
      (∫p,energy OCap q m (backward q s) p ∂(OCap).measure)≤
        C0^2*(∫p,energy OCyl q m s p ∂(OCyl).measure) := by
  letI := CS
  obtain ⟨B0,hB0,hb⟩ := P043CylinderCutoffCovariantBounds.Incoming.bounds x d n hn S hS anchor B m
  refine ⟨multiplierBudget 4 q m B0,multiplierBudget_nonneg 4 q m hB0,?_⟩
  intro s
  exact P043GlobalPartialMeasureIntegration.integral_bound (F).symm (OCyl).measure (OCap).measure (F).target (F).source
    (F).open_target.measurableSet
    ((F).symm.toOpenPartialHomeomorph.continuousOn.aemeasurable (F).open_target.measurableSet)
    (P043CoreCapCylinderMeasure.Incoming.fromCap_map x d n hn S hS anchor B)
    (energy OCyl q m s) (energy OCap q m (backward q s))
    (energy_integrable OCyl q m s) (energy_integrable OCap q m (backward q s))
    (energy_nonneg OCyl q m s)
    (inverse_zero x d n hn S hS hAb anchor B capDelta capMu q m s)
    (multiplierBudget 4 q m B0)
    (inverse_point x d n hn S hS hAb anchor B capDelta capMu cylinderDelta cylinderMu q m s B0 hB0
      (fun k hk i z hz=>(hb k hk i z hz).1))
#print axioms forward_integral_bound
#print axioms inverse_integral_bound
end Incoming
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCapCylinderNativeBound
