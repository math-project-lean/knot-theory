import P043GlobalPartialCopyPointEnergy
import P043CoreCapCylinderMatchedCharts
import P053E29OriginalIncomingCylinderAtlas
import P053E29OriginalOutgoingCylinderAtlas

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
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCapCylinderMetric
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity SourceCapFilledHausdorff
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037ActualNative P037OriginalFlat P039FlatSignedSource
open P037IncomingGeometry P037IncomingAuxiliary P037IncomingShort
open P043RotationPartialCopy
open P043CoreCapCylinderPositiveMetric P043GlobalPartialCopyPointEnergy
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

namespace Incoming
local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C0" => P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C0 cal
local notation "cv" => P037OrientedGeometry.charts_cover (𝓡 4) C0 cal
  (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le)
local notation "D" => P043IncomingCylinderAtlas.oldCharts
local notation "dcv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor B
local notation "gin" => P037IncomingOriented.nativeMetric x d n hn S anchor B hS
local notation "gout" => P037ProductOriented.incomingCylinderMetric x d n hn S hS

theorem geometry : letI := CS; MetricPairs (𝓡 4) SphereTimeModel C cv D dcv F gin gout := by
  letI := CS
  intro p hp
  have ht : p.2<2+B.gamma := by
    simpa only [P043RotationIncomingCylinderPosting.toCap_source,mem_setOf_eq] using hp
  let q : ShortTail B.gamma := (p.1,⟨2-p.2,by change -B.gamma<2-p.2;linarith only [ht]⟩)
  have he : F p=shortTailPoint x d B.gamma B.gamma_lt_width.le q :=
    P043RotationIncomingCylinderPosting.toCap_value x d n S hn anchor B p ht
  have hq : (q.1,2-q.2.val)=p := by
    apply Prod.ext
    · rfl
    · dsimp [q]
      ring
  have hcharts := P043CoreCapCylinderMatchedCharts.incoming x d n hn S anchor B q
  let ia : IncomingChartIndex×ℝ := Classical.choose hcharts
  let a : Bool := Classical.choose (Classical.choose_spec hcharts)
  let b : Bool := Classical.choose (Classical.choose_spec (Classical.choose_spec hcharts))
  have hpair := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hcharts))
  have hc := hpair.1
  have hd := hpair.2
  let i : (P037IncomingOriented.nativeAtlas x d B.gamma B.gamma_pos B.gamma_lt_width.le).Chart := (.inr ia,a)
  let j := ((ia.1,-ia.2),b)
  have hd' := (congrArg (fun point : IncomingCylinder => point∈(D j).source) hq).mp hd
  have hc' := (congrArg (fun point : ActualIncomingNativeCap x d => point∈(C i).source) he).mpr hc
  let R := P043CoreCapCylinderPositiveMetric.incoming x d n hn S anchor B ia a b
  refine ⟨i,j,hd',hc',?_⟩
  intro z hz v w
  change (gout).tensor j (R z) (fderiv ℝ R z v) (fderiv ℝ R z w)=(gin).tensor i z v w
  have hder := P043CoreCapCylinderPositiveMetric.incoming_derivative x d n hn S anchor B ia a b z hz
  have hv := DFunLike.congr_fun hder v
  have hw := DFunLike.congr_fun hder w
  have hmetric := P043CoreCapCylinderPositiveMetric.incoming_metric x d n hn S anchor B hS ia a b z hz v w
  exact (congrArg₂ (fun u t => (gout).tensor j (R z) u t) hv hw).trans hmetric

theorem inverse_geometry : letI := CS;
    MetricPairs SphereTimeModel (𝓡 4) D dcv C cv (F).symm gout gin := by
  letI := CS
  exact metricPairs_symm (𝓡 4) SphereTimeModel C cv D dcv F gin gout
    (geometry x d n hn S hS anchor B)

end Incoming

namespace Outgoing
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local notation "C0" => P037OutgoingCalibration.actualCharts x d n hn S anchor B hS
local notation "cal" => P037OutgoingCalibration.calibration x d n hn S anchor B hS
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C0 cal
local notation "cv" => P037OrientedGeometry.charts_cover (𝓡 4) C0 cal
  (P037OutgoingAtlas.charts_cover x d n hn S anchor B)
local notation "D" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "dcv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "F" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor B hS
local notation "gin" => P037OutgoingOriented.nativeMetric x d n hn S anchor B hS
local notation "gout" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor B

theorem geometry : letI := CS; MetricPairs (𝓡 4) OutgoingNativeProductModel C cv D dcv F gin gout := by
  letI := CS
  intro p hp
  have ht : p.2<2+B.gamma := by
    simpa only [P043RotationOutgoingCylinderPosting.toCap_source,mem_setOf_eq] using hp
  let q : OutgoingBoundary x d n×gg40SignedTailTime B.gamma :=
    (p.1,⟨2-p.2,by change -B.gamma<2-p.2;linarith only [ht]⟩)
  have he : F p=actualGG40SignedTailPosting x d n hn S anchor B q :=
    P043RotationOutgoingCylinderPosting.toCap_value x d n hn S anchor B hS p ht
  have hq : (q.1,2-q.2.val)=p := by
    apply Prod.ext
    · rfl
    · dsimp [q]
      ring
  have hcharts := P043CoreCapCylinderMatchedCharts.outgoing x d n hn S anchor B hS q
  let ia : OutgoingChartIndex x d n hn×ℝ := Classical.choose hcharts
  let a : Bool := Classical.choose (Classical.choose_spec hcharts)
  let b : Bool := Classical.choose (Classical.choose_spec (Classical.choose_spec hcharts))
  have hpair := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hcharts))
  have hc := hpair.1
  have hd := hpair.2
  let i : (P037OutgoingOriented.nativeAtlas x d n hn S anchor B hS).Chart := (.inr ia,a)
  let j := ((ia.1,-ia.2),b)
  have hd' := (congrArg (fun point : OutgoingCylinder x d n => point∈(D j).source) hq).mp hd
  have hc' := (congrArg (fun point : ActualOutgoingAuxiliaryNativeCap x d n hn => point∈(C i).source) he).mpr hc
  let R := P043CoreCapCylinderPositiveMetric.outgoing x d n hn S anchor B hS ia a b
  refine ⟨i,j,hd',hc',?_⟩
  intro z hz v w
  change (gout).tensor j (R z) (fderiv ℝ R z v) (fderiv ℝ R z w)=(gin).tensor i z v w
  have hder := P043CoreCapCylinderPositiveMetric.outgoing_derivative x d n hn S anchor B hS ia a b z hz
  have hv := DFunLike.congr_fun hder v
  have hw := DFunLike.congr_fun hder w
  have hmetric := P043CoreCapCylinderPositiveMetric.outgoing_metric x d n hn S anchor B hS ia a b z hz v w
  exact (congrArg₂ (fun u t => (gout).tensor j (R z) u t) hv hw).trans hmetric

theorem inverse_geometry : letI := CS;
    MetricPairs OutgoingNativeProductModel (𝓡 4) D dcv C cv (F).symm gout gin := by
  letI := CS
  exact metricPairs_symm (𝓡 4) OutgoingNativeProductModel C cv D dcv F gin gout
    (geometry x d n hn S hS anchor B)

end Outgoing

#print axioms Incoming.geometry
#print axioms Outgoing.geometry
#print axioms Incoming.inverse_geometry
#print axioms Outgoing.inverse_geometry
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCapCylinderMetric
