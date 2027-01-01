import P043CoreCapCylinderIncoming
import P043CoreCapCylinderOutgoing
import P043CoreCapCylinderTargetGeometry
import P043CoreCapCylinderMatchedCharts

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

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderNativeTarget
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity SourceCapFilledHausdorff
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037ActualNative P037OriginalFlat P039FlatSignedSource
open P037IncomingGeometry P037IncomingAuxiliary P037IncomingShort
open P043RotationPartialCopy P043RotationPhysicalCutoff
open P043CoreCapCylinderTargetGeometry P043CoreCapCylinderPositiveMetric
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
local notation "fN" => P043RotationIncomingCapCutoff.f x d n S hn anchor B
local notation "fZ" => fIncoming x d n S hn anchor B
local notation "hfN" => P043CoreCapCylinderSupport.Incoming.cap_f_support x d n S hn anchor B
local notation "hfZ" => P043CoreCapCylinderSupport.Incoming.cylinder_f_support x d n S hn anchor B

set_option backward.isDefEq.respectTransparency true in
theorem geometry : letI := CS; PositivePairs (𝓡 4) SphereTimeModel C cv D dcv F gin gout := by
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
  have hz : C i (F p)∈R.source := by
    refine ⟨(C i).map_source hc',?_⟩
    change (C i).symm (C i (F p))∈(F).target ∧ (F).symm ((C i).symm (C i (F p)))∈(D j).source
    exact (congrArg (fun point : ActualIncomingNativeCap x d =>
      point∈(F).target ∧ (F).symm point∈(D j).source) ((C i).left_inv hc')).mpr
      ⟨(F).map_source hp,
        (congrArg (fun point : IncomingCylinder => point∈(D j).source) ((F).left_inv hp)).mpr hd'⟩
  have hv : R (C i (F p))=D j p := by
    change D j ((F).symm ((C i).symm (C i (F p))))=D j p
    exact (congrArg (fun point : ActualIncomingNativeCap x d => D j ((F).symm point))
      ((C i).left_inv hc')).trans
      (congrArg (fun point : IncomingCylinder => D j point) ((F).left_inv hp))
  refine ⟨i,j,reflection a b,hd',hc',
    incoming_derivative x d n hn S anchor B ia a b _ hz,?_,
    incoming_positive x d n hn S anchor B ia a b _ hz⟩
  intro v w
  have hm := incoming_metric x d n hn S anchor B hS ia a b (C i (F p)) hz v w
  have hpoint := congrArg (fun point : NativeE 4 =>
    (gout).tensor j point (reflection a b v) (reflection a b w)) hv
  exact hpoint.symm.trans hm


def toCylinder (capDelta cylinderDelta cylinderMu : ℝ) :
    (P039ActualCapChannel.Incoming.channel x d n hn S hS hAb anchor B capDelta).TargetCore →ₗ[ℝ]
    (P043N01CylinderChannels.Incoming.channel x d n hn S hS hAb anchor B cylinderDelta cylinderMu).TargetCore := by
  letI := CS
  exact P043CoreCapCylinderTargetTransport.linear x d S hS hAb anchor (𝓡 4) SphereTimeModel C cv D dcv
    F fZ fN (incoming_f_smooth x d n S hn anchor B) hfZ hfN
    (P043CoreCapCylinderIncoming.match_source x d n S hn anchor B) gin gout
    P037ProductOriented.incomingCylinderLaws
    (matched (𝓡 4) SphereTimeModel C cv D dcv F gin gout
      (geometry x d n hn S hS anchor B) fZ hfZ)

theorem scalar_read (capDelta cylinderDelta cylinderMu : ℝ)
    (s : (P039ActualCapChannel.Incoming.channel x d n hn S hS hAb anchor B capDelta).TargetCore) :
    (toCylinder x d n hn S hS hAb anchor B capDelta cylinderDelta cylinderMu s).1=
      P043CoreCapCylinderIncoming.toCylinder x d n S hn hS hAb anchor B 0 s.1 := rfl

/-- The genuine two-form output has exactly the existing signed ordered
two-slot copy, so the physical quotient receives the original signed law. -/
theorem ordered_two_read (capDelta cylinderDelta cylinderMu : ℝ)
    (s : (P039ActualCapChannel.Incoming.channel x d n hn S hS hAb anchor B capDelta).TargetCore) :
    NativeTargetJets.alternatingCoreToOrdered
      (P043N01CylinderChannels.Incoming.channel x d n hn S hS hAb anchor B cylinderDelta cylinderMu).alternating2
      ((P043N01CylinderChannels.Incoming.channel x d n hn S hS hAb anchor B cylinderDelta cylinderMu).ordered 2)
      ((toCylinder x d n hn S hS hAb anchor B capDelta cylinderDelta cylinderMu s).2.val)=
    P043CoreCapCylinderIncoming.toCylinder x d n S hn hS hAb anchor B 2
      (NativeTargetJets.alternatingCoreToOrdered
        (P039ActualCapChannel.Incoming.channel x d n hn S hS hAb anchor B capDelta).alternating2
        ((P039ActualCapChannel.Incoming.channel x d n hn S hS hAb anchor B capDelta).ordered 2) s.2.val) := by
  letI := CS
  exact P043CoreCapCylinderAlternatingTransport.paired_inclusion x d S hS hAb anchor
    (𝓡 4) SphereTimeModel C cv D dcv F fZ fN (incoming_f_smooth x d n S hn anchor B) hfZ hfN
    (P043CoreCapCylinderIncoming.match_source x d n S hn anchor B) s.2.val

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
local notation "fN" => P043RotationOutgoingCapCutoff.f x d n S hn anchor B hS
local notation "fZ" => fOutgoing x d n S hn anchor B
local notation "hfN" => P043CoreCapCylinderSupport.Outgoing.cap_f_support x d n S hn anchor B hS
local notation "hfZ" => P043CoreCapCylinderSupport.Outgoing.cylinder_f_support x d n S hn anchor B hS

theorem geometry : letI := CS; PositivePairs (𝓡 4) OutgoingNativeProductModel C cv D dcv F gin gout := by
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
  have hz : C i (F p)∈R.source := by
    refine ⟨(C i).map_source hc',?_⟩
    change (C i).symm (C i (F p))∈(F).target ∧ (F).symm ((C i).symm (C i (F p)))∈(D j).source
    exact (congrArg (fun point : ActualOutgoingAuxiliaryNativeCap x d n hn =>
      point∈(F).target ∧ (F).symm point∈(D j).source) ((C i).left_inv hc')).mpr
      ⟨(F).map_source hp,
        (congrArg (fun point : OutgoingCylinder x d n => point∈(D j).source) ((F).left_inv hp)).mpr hd'⟩
  have hv : R (C i (F p))=D j p := by
    change D j ((F).symm ((C i).symm (C i (F p))))=D j p
    exact (congrArg (fun point : ActualOutgoingAuxiliaryNativeCap x d n hn => D j ((F).symm point))
      ((C i).left_inv hc')).trans
      (congrArg (fun point : OutgoingCylinder x d n => D j point) ((F).left_inv hp))
  refine ⟨i,j,reflection a b,hd',hc',
    outgoing_derivative x d n hn S anchor B hS ia a b _ hz,?_,
    outgoing_positive x d n hn S anchor B hS ia a b _ hz⟩
  intro v w
  have hm := outgoing_metric x d n hn S anchor B hS ia a b (C i (F p)) hz v w
  rw [hv] at hm
  exact hm


def toCylinder (capDelta cylinderDelta cylinderMu : ℝ) :
    (P039ActualCapChannel.Outgoing.channel x d n hn S hS hAb anchor B capDelta).TargetCore →ₗ[ℝ]
    (P043N01CylinderChannels.Outgoing.channel x d n hn S hS hAb anchor B cylinderDelta cylinderMu).TargetCore := by
  letI := CS
  exact P043CoreCapCylinderTargetTransport.linear x d S hS hAb anchor (𝓡 4) OutgoingNativeProductModel C cv D dcv
    F fZ fN (outgoing_f_smooth x d n S hn anchor B hS) hfZ hfN
    (P043CoreCapCylinderOutgoing.match_source x d n S hn hS anchor B) gin gout
    (P037ProductOriented.outgoingCylinderLaws x d n hn)
    (matched (𝓡 4) OutgoingNativeProductModel C cv D dcv F gin gout
      (geometry x d n hn S hS anchor B) fZ hfZ)

theorem scalar_read (capDelta cylinderDelta cylinderMu : ℝ)
    (s : (P039ActualCapChannel.Outgoing.channel x d n hn S hS hAb anchor B capDelta).TargetCore) :
    (toCylinder x d n hn S hS hAb anchor B capDelta cylinderDelta cylinderMu s).1=
      P043CoreCapCylinderOutgoing.toCylinder x d n S hn hS hAb anchor B 0 s.1 := rfl

/-- The genuine two-form output has exactly the existing signed ordered
two-slot copy, so the physical quotient receives the original signed law. -/
theorem ordered_two_read (capDelta cylinderDelta cylinderMu : ℝ)
    (s : (P039ActualCapChannel.Outgoing.channel x d n hn S hS hAb anchor B capDelta).TargetCore) :
    NativeTargetJets.alternatingCoreToOrdered
      (P043N01CylinderChannels.Outgoing.channel x d n hn S hS hAb anchor B cylinderDelta cylinderMu).alternating2
      ((P043N01CylinderChannels.Outgoing.channel x d n hn S hS hAb anchor B cylinderDelta cylinderMu).ordered 2)
      ((toCylinder x d n hn S hS hAb anchor B capDelta cylinderDelta cylinderMu s).2.val)=
    P043CoreCapCylinderOutgoing.toCylinder x d n S hn hS hAb anchor B 2
      (NativeTargetJets.alternatingCoreToOrdered
        (P039ActualCapChannel.Outgoing.channel x d n hn S hS hAb anchor B capDelta).alternating2
        ((P039ActualCapChannel.Outgoing.channel x d n hn S hS hAb anchor B capDelta).ordered 2) s.2.val) := by
  letI := CS
  exact P043CoreCapCylinderAlternatingTransport.paired_inclusion x d S hS hAb anchor
    (𝓡 4) OutgoingNativeProductModel C cv D dcv F fZ fN (outgoing_f_smooth x d n S hn anchor B hS) hfZ hfN
    (P043CoreCapCylinderOutgoing.match_source x d n S hn hS anchor B) s.2.val

end Outgoing

#print axioms Incoming.toCylinder
#print axioms Outgoing.toCylinder
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderNativeTarget
