import P043GlobalOutgoingCapCylinderPointBound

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

namespace Outgoing
local instance outgoingIntegralBoundaryT2 : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance outgoingIntegralBoundaryCharted : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance outgoingIntegralCapT2 : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local notation "RawCharts" => P037OutgoingCalibration.actualCharts x d n hn S anchor B hS
local notation "cal" => P037OutgoingCalibration.calibration x d n hn S anchor B hS
local notation "C" => P037OrientedGeometry.charts (𝓡 4) RawCharts cal
local notation "cv" => P037OrientedGeometry.charts_cover (𝓡 4) RawCharts cal
  (P037OutgoingAtlas.charts_cover x d n hn S anchor B)
local notation "D" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "dcv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "F" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor B hS
local notation "gin" => P037OutgoingOriented.nativeMetric x d n hn S anchor B hS
local notation "gout" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor B
local notation "fN" => P043RotationOutgoingCapCutoff.f x d n S hn anchor B hS
local notation "fZ" => fOutgoing x d n S hn anchor B
local notation "hfN" => P043CoreCapCylinderSupport.Outgoing.cap_f_support x d n S hn anchor B hS
local notation "hfZ" => P043CoreCapCylinderSupport.Outgoing.cylinder_f_support x d n S hn anchor B hS

local instance outgoingIntegralBoundaryMeasurable : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance outgoingIntegralBoundaryBorel : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩
local instance outgoingIntegralCapMeasurable : MeasurableSpace N := borel _
local instance outgoingIntegralCapBorel : BorelSpace N := ⟨rfl⟩
variable (capDelta capMu cylinderDelta cylinderMu : ℝ)
local notation "OCap" => P043N01CapWeights.Outgoing.channel x d n hn S hS hAb anchor B capDelta capMu
local notation "OCyl" => P043N01CylinderChannels.Outgoing.channel x d n hn S hS hAb anchor B cylinderDelta cylinderMu
local notation "forward" => P043CoreCapCylinderOutgoing.toCylinder x d n S hn hS hAb anchor B
local notation "backward" => P043CoreCapCylinderOutgoing.toCap x d n S hn hS hAb anchor B
local notation "A" => P037NativeAtlas.ofDiffeomorphicCover (𝓡 4) C cv
local notation "Z" => P037NativeAtlas.ofDiffeomorphicCover OutgoingNativeProductModel D dcv

theorem forward_integral_bound (q m : ℕ) :
    letI := CS
    ∃C0 : ℝ,0≤C0 ∧ ∀s : P043CoreCapCylinderOutgoing.CapCore x d n S hn hS hAb anchor B q,
      (∫p,energy OCyl q m (forward q s) p ∂(OCyl).measure)≤
        C0^2*(∫p,energy OCap q m s p ∂(OCap).measure) := by
  letI := CS
  obtain ⟨B0,hB0,hb⟩ := P043CapCutoffCovariantBounds.Outgoing.bounds x d n hn S hS anchor B m
  refine ⟨multiplierBudget 4 q m B0,multiplierBudget_nonneg 4 q m hB0,?_⟩
  intro s
  exact P043GlobalPartialMeasureIntegration.integral_bound F (OCap).measure (OCyl).measure (F).source (F).target
    (F).open_source.measurableSet
    ((F).toOpenPartialHomeomorph.continuousOn.aemeasurable (F).open_source.measurableSet)
    (P043CoreCapCylinderMeasure.Outgoing.toCap_map x d n hn S hS anchor B)
    (energy OCap q m s) (energy OCyl q m (forward q s))
    (energy_integrable OCap q m s) (energy_integrable OCyl q m (forward q s))
    (energy_nonneg OCap q m s)
    (forward_zero x d n hn S hS hAb anchor B cylinderDelta cylinderMu q m s)
    (multiplierBudget 4 q m B0)
    (forward_point x d n hn S hS hAb anchor B capDelta capMu cylinderDelta cylinderMu q m s B0 hB0
      (fun k hk i z hz=>(hb k hk i z hz).1))

theorem inverse_integral_bound (q m : ℕ) :
    letI := CS
    ∃C0 : ℝ,0≤C0 ∧ ∀s : P043CoreCapCylinderOutgoing.CylinderCore x d n S hn hS hAb anchor q,
      (∫p,energy OCap q m (backward q s) p ∂(OCap).measure)≤
        C0^2*(∫p,energy OCyl q m s p ∂(OCyl).measure) := by
  letI := CS
  obtain ⟨B0,hB0,hb⟩ := P043CylinderCutoffCovariantBounds.Outgoing.bounds x d n hn S hS anchor B m
  refine ⟨multiplierBudget 4 q m B0,multiplierBudget_nonneg 4 q m hB0,?_⟩
  intro s
  exact P043GlobalPartialMeasureIntegration.integral_bound (F).symm (OCyl).measure (OCap).measure (F).target (F).source
    (F).open_target.measurableSet
    ((F).symm.toOpenPartialHomeomorph.continuousOn.aemeasurable (F).open_target.measurableSet)
    (P043CoreCapCylinderMeasure.Outgoing.fromCap_map x d n hn S hS anchor B)
    (energy OCyl q m s) (energy OCap q m (backward q s))
    (energy_integrable OCyl q m s) (energy_integrable OCap q m (backward q s))
    (energy_nonneg OCyl q m s)
    (inverse_zero x d n hn S hS hAb anchor B capDelta capMu q m s)
    (multiplierBudget 4 q m B0)
    (inverse_point x d n hn S hS hAb anchor B capDelta capMu cylinderDelta cylinderMu q m s B0 hB0
      (fun k hk i z hz=>(hb k hk i z hz).1))
#print axioms forward_integral_bound
#print axioms inverse_integral_bound
end Outgoing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCapCylinderNativeBound
