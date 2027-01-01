import FrameTransfer
import AlignedCharts
import NativePairNorm
import K036SourceInverse
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 9600
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace Knot036.Back

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity SourceCapFilledHausdorff
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037ActualNative P037OriginalFlat P039FlatSignedSource
open P037IncomingGeometry P037IncomingAuxiliary P037IncomingShort
open P043RotationPartialCopy
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary

private theorem inverse_coordinate_transport
    (R V : PartialDiffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4) E4 E4 ∞)
    (T : E4 ≃L[ℝ] E4)
    (hsource : V.source ⊆ R.target) (hvalue : (V : E4 → E4) = (R.symm : E4 → E4))
    (g h : E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (hder : ∀ z ∈ R.source, fderiv ℝ R z = T.toContinuousLinearMap)
    (hmetric : ∀ z ∈ R.source, ∀ v w : E4, h (R z) (T v) (T w) = g z v w) :
    (∀ y ∈ V.source, fderiv ℝ V y = T.symm.toContinuousLinearMap) ∧
      (∀ y ∈ V.source, ∀ v w : E4, g (V y) (T.symm v) (T.symm w) = h y v w) := by
  constructor
  · intro y hy
    let z := R.symm y
    have hz : z ∈ R.source := R.map_target (hsource hy)
    have hp : R z = y := R.right_inv (hsource hy)
    have hd := P043CoreCapCylinderPositiveHodge.inverse_derivative R T z hz (hder z hz)
    exact (congrArg (fun f : E4 → E4 => fderiv ℝ f y) hvalue).trans
      ((congrArg (fun q : E4 => fderiv ℝ R.symm q) hp).symm.trans hd)
  · intro y hy v w
    let z := R.symm y
    have hz : z ∈ R.source := R.map_target (hsource hy)
    have hp : R z = y := R.right_inv (hsource hy)
    have hm := hmetric z hz (T.symm v) (T.symm w)
    have hY := congrArg (fun q : E4 => h q (T (T.symm v)) (T (T.symm w))) hp
    have hW := congrArg₂ (fun a b : E4 => h y a b)
      (T.apply_symm_apply v) (T.apply_symm_apply w)
    have hZ := congrArg (fun q : E4 => g q (T.symm v) (T.symm w)) (congrFun hvalue y)
    exact hZ.trans (hm.symm.trans (hY.trans hW))

section ChartInverse

universe v w r w' r'

private theorem extend_matched_charts
    {M N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
    {E' : Type w'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type r'} [TopologicalSpace H'] [ChartedSpace H' N]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    {ι κ : Type v}
    (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
    (D : κ → PartialDiffeomorph J 𝓘(ℝ,NativeE 4) N (NativeE 4) ∞)
    (F : PartialDiffeomorph J I N M ∞)
    (g : ι → E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (h : κ → E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (p : N)
    (hCharts : ∃ i j, ∃ (T : E4 ≃L[ℝ] E4),
    p ∈ (D j).source ∧ (F) p ∈ (C i).source ∧ 0 < T.toLinearMap.det ∧
    (∀ z ∈ (chartMap J I D C F.symm j i).source, fderiv ℝ (chartMap J I D C F.symm j i) z = T.toContinuousLinearMap) ∧
    (∀ z ∈ (chartMap J I D C F.symm j i).source, ∀ v w : E4,
      h j ((chartMap J I D C F.symm j i) z) (T v) (T w) = g i z v w)) :
    ∃ i j, ∃ (T : E4 ≃L[ℝ] E4),
    p ∈ (D j).source ∧ (F) p ∈ (C i).source ∧ 0 < T.toLinearMap.det ∧
    (∀ z ∈ (chartMap J I D C F.symm j i).source, fderiv ℝ (chartMap J I D C F.symm j i) z = T.toContinuousLinearMap) ∧
    (∀ z ∈ (chartMap J I D C F.symm j i).source, ∀ v w : E4,
      h j ((chartMap J I D C F.symm j i) z) (T v) (T w) = g i z v w) ∧
    0 < T.symm.toLinearMap.det ∧
    (∀ y ∈ (chartMap I J C D F i j).source, fderiv ℝ (chartMap I J C D F i j) y = T.symm.toContinuousLinearMap) ∧
    (∀ y ∈ (chartMap I J C D F i j).source, ∀ v w : E4,
      g i ((chartMap I J C D F i j) y) (T.symm v) (T.symm w) = h j y v w) := by
  obtain ⟨i,j,T,hj,hi,hpos,hder,hmetric⟩ := hCharts
  let R := chartMap J I D C F.symm j i
  let V := chartMap I J C D F i j
  have hSource : V.source ⊆ R.target := fun _ hy => ⟨⟨hy.1,hy.2.1⟩,hy.2.2⟩
  have hValue : (V : E4 → E4) = (R.symm : E4 → E4) := rfl
  exact ⟨i,j,T,hj,hi,hpos,hder,hmetric,
    P043CoreCapCylinderPositiveHodge.inverse_positive T hpos,
    inverse_coordinate_transport R V T hSource hValue (g i) (h j) hder hmetric⟩

end ChartInverse

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

namespace Incoming

local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C0" => P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "D" => P043IncomingCylinderAtlas.oldCharts
local notation "J" => SphereTimeModel
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor B
local notation "gin" => P037IncomingOriented.nativeMetric x d n hn S anchor B hS
local notation "gout" => P037ProductOriented.incomingCylinderMetric x d n hn S hS
local notation "C" => P037OrientedGeometry.charts (𝓡 4) (C0) (cal)
local notation "capToCylinder[" i "," j "]" => chartMap (J) (𝓡 4) (D) (C) (F).symm j i
local notation "cylinderToCap[" i "," j "]" => chartMap (𝓡 4) (J) (C) (D) (F) i j


theorem matched_charts : letI := CS; ∀ p ∈ (F).source,
    ∃ i j, ∃ (T : E4 ≃L[ℝ] E4),
    p ∈ (D j).source ∧ (F) p ∈ (C i).source ∧ 0 < T.toLinearMap.det ∧
    (∀ z ∈ (capToCylinder[i,j]).source, fderiv ℝ (capToCylinder[i,j]) z = T.toContinuousLinearMap) ∧
    (∀ z ∈ (capToCylinder[i,j]).source, ∀ v w : E4,
      (gout).tensor j ((capToCylinder[i,j]) z) (T v) (T w) = (gin).tensor i z v w) := by
  letI := CS
  intro p hp
  have ht : p.2 < 2+B.gamma := by
    simpa only [P043RotationIncomingCylinderPosting.toCap_source,mem_setOf_eq] using hp
  let q : ShortTail B.gamma := (p.1,⟨2-p.2,by
    change -B.gamma < 2-p.2
    linarith only [ht]⟩)
  have he : (F) p = shortTailPoint x d B.gamma B.gamma_lt_width.le q :=
    P043RotationIncomingCylinderPosting.toCap_value x d n S hn anchor B p ht
  have hq : (q.1,2-q.2.val) = p := Prod.ext rfl (by dsimp [q]; ring)
  have hcharts := P043CoreCapCylinderMatchedCharts.incoming x d n hn S anchor B q
  let ia : IncomingChartIndex × ℝ := Classical.choose hcharts
  let a : Bool := Classical.choose (Classical.choose_spec hcharts)
  let b : Bool := Classical.choose (Classical.choose_spec (Classical.choose_spec hcharts))
  have hpair := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hcharts))
  let i : (P037IncomingOriented.nativeAtlas x d B.gamma B.gamma_pos B.gamma_lt_width.le).Chart := (.inr ia,a)
  let j := ((ia.1,-ia.2),b)
  have hj : p ∈ (D j).source :=
    (congrArg (fun point : IncomingCylinder => point ∈ (D j).source) hq).mp hpair.2
  have hi : (F) p ∈ (C i).source :=
    (congrArg (fun point : ActualIncomingNativeCap x d => point ∈ (C i).source) he).mpr hpair.1
  let z := C i ((F) p)
  have hz : z ∈ (capToCylinder[i,j]).source := by
    refine ⟨(C i).map_source hi,?_⟩
    change (C i).symm z ∈ (F).target ∧ (F).symm ((C i).symm z) ∈ (D j).source
    exact (congrArg (fun r : ActualIncomingNativeCap x d =>
      r ∈ (F).target ∧ (F).symm r ∈ (D j).source) ((C i).left_inv hi)).mpr
      ⟨(F).map_source hp,
        (congrArg (fun r : IncomingCylinder => r ∈ (D j).source) ((F).left_inv hp)).mpr hj⟩
  let T := P043CoreCapCylinderPositiveMetric.reflection a b
  have hPositive := P043CoreCapCylinderPositiveMetric.incoming_positive x d n hn S anchor B ia a b z hz
  refine ⟨i,j,T,hj,hi,hPositive,?_,?_⟩
  · intro y hy
    k036_done P043CoreCapCylinderPositiveMetric.incoming_derivative x d n hn S anchor B ia a b y hy
  · intro y hy v w
    k036_done P043CoreCapCylinderPositiveMetric.incoming_metric x d n hn S anchor B hS ia a b y hy v w


set_option maxHeartbeats 5000000 in
theorem matched_charts_inverse : letI := CS; ∀ p ∈ (F).source,
    ∃ i j, ∃ (T : E4 ≃L[ℝ] E4),
    p ∈ (D j).source ∧ (F) p ∈ (C i).source ∧ 0 < T.toLinearMap.det ∧
    (∀ z ∈ (capToCylinder[i,j]).source, fderiv ℝ (capToCylinder[i,j]) z = T.toContinuousLinearMap) ∧
    (∀ z ∈ (capToCylinder[i,j]).source, ∀ v w : E4,
      (gout).tensor j ((capToCylinder[i,j]) z) (T v) (T w) = (gin).tensor i z v w) ∧
    0 < T.symm.toLinearMap.det ∧
    (∀ y ∈ (cylinderToCap[i,j]).source, fderiv ℝ (cylinderToCap[i,j]) y = T.symm.toContinuousLinearMap) ∧
    (∀ y ∈ (cylinderToCap[i,j]).source, ∀ v w : E4,
      (gin).tensor i ((cylinderToCap[i,j]) y) (T.symm v) (T.symm w) = (gout).tensor j y v w) := by
  letI := CS
  intro p hp
  have hc := matched_charts x d n hn S hS anchor B p hp
  k036_done extend_matched_charts (𝓡 4) (J) (C) (D) (F)
    (gin).tensor (gout).tensor p hc

#print axioms matched_charts
#print axioms matched_charts_inverse

end Incoming

namespace Outgoing

local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "C0" => P037OutgoingCalibration.actualCharts x d n hn S anchor B hS
local notation "cal" => P037OutgoingCalibration.calibration x d n hn S anchor B hS
local notation "D" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "J" => OutgoingNativeProductModel
local notation "F" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor B hS
local notation "gin" => P037OutgoingOriented.nativeMetric x d n hn S anchor B hS
local notation "gout" => P037ProductOriented.outgoingCylinderMetric x d n hn S anchor B
local notation "C" => P037OrientedGeometry.charts (𝓡 4) (C0) (cal)
local notation "capToCylinder[" i "," j "]" => chartMap (J) (𝓡 4) (D) (C) (F).symm j i
local notation "cylinderToCap[" i "," j "]" => chartMap (𝓡 4) (J) (C) (D) (F) i j


theorem matched_charts : letI := CS; ∀ p ∈ (F).source,
    ∃ i j, ∃ (T : E4 ≃L[ℝ] E4),
    p ∈ (D j).source ∧ (F) p ∈ (C i).source ∧ 0 < T.toLinearMap.det ∧
    (∀ z ∈ (capToCylinder[i,j]).source, fderiv ℝ (capToCylinder[i,j]) z = T.toContinuousLinearMap) ∧
    (∀ z ∈ (capToCylinder[i,j]).source, ∀ v w : E4,
      (gout).tensor j ((capToCylinder[i,j]) z) (T v) (T w) = (gin).tensor i z v w) := by
  letI := CS
  intro p hp
  have ht : p.2 < 2+B.gamma := by
    simpa only [P043RotationOutgoingCylinderPosting.toCap_source,mem_setOf_eq] using hp
  let q : OutgoingBoundary x d n × gg40SignedTailTime B.gamma := (p.1,⟨2-p.2,by
    change -B.gamma < 2-p.2
    linarith only [ht]⟩)
  have he : (F) p = actualGG40SignedTailPosting x d n hn S anchor B q :=
    P043RotationOutgoingCylinderPosting.toCap_value x d n hn S anchor B hS p ht
  have hq : (q.1,2-q.2.val) = p := Prod.ext rfl (by dsimp [q]; ring)
  have hcharts := P043CoreCapCylinderMatchedCharts.outgoing x d n hn S anchor B hS q
  let ia : OutgoingChartIndex x d n hn × ℝ := Classical.choose hcharts
  let a : Bool := Classical.choose (Classical.choose_spec hcharts)
  let b : Bool := Classical.choose (Classical.choose_spec (Classical.choose_spec hcharts))
  have hpair := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hcharts))
  let i : (P037OutgoingOriented.nativeAtlas x d n hn S anchor B hS).Chart := (.inr ia,a)
  let j := ((ia.1,-ia.2),b)
  have hj : p ∈ (D j).source :=
    (congrArg (fun point : OutgoingCylinder x d n => point ∈ (D j).source) hq).mp hpair.2
  have hi : (F) p ∈ (C i).source :=
    (congrArg (fun point : ActualOutgoingAuxiliaryNativeCap x d n hn => point ∈ (C i).source) he).mpr hpair.1
  let z := C i ((F) p)
  have hz : z ∈ (capToCylinder[i,j]).source := by
    refine ⟨(C i).map_source hi,?_⟩
    change (C i).symm z ∈ (F).target ∧ (F).symm ((C i).symm z) ∈ (D j).source
    exact (congrArg (fun r : ActualOutgoingAuxiliaryNativeCap x d n hn =>
      r ∈ (F).target ∧ (F).symm r ∈ (D j).source) ((C i).left_inv hi)).mpr
      ⟨(F).map_source hp,
        (congrArg (fun r : OutgoingCylinder x d n => r ∈ (D j).source) ((F).left_inv hp)).mpr hj⟩
  let T := P043CoreCapCylinderPositiveMetric.reflection a b
  have hPositive := P043CoreCapCylinderPositiveMetric.outgoing_positive x d n hn S anchor B hS ia a b z hz
  refine ⟨i,j,T,hj,hi,hPositive,?_,?_⟩
  · intro y hy
    k036_done P043CoreCapCylinderPositiveMetric.outgoing_derivative x d n hn S anchor B hS ia a b y hy
  · intro y hy v w
    k036_done P043CoreCapCylinderPositiveMetric.outgoing_metric x d n hn S anchor B hS ia a b y hy v w


set_option maxHeartbeats 5000000 in
theorem matched_charts_inverse : letI := CS; ∀ p ∈ (F).source,
    ∃ i j, ∃ (T : E4 ≃L[ℝ] E4),
    p ∈ (D j).source ∧ (F) p ∈ (C i).source ∧ 0 < T.toLinearMap.det ∧
    (∀ z ∈ (capToCylinder[i,j]).source, fderiv ℝ (capToCylinder[i,j]) z = T.toContinuousLinearMap) ∧
    (∀ z ∈ (capToCylinder[i,j]).source, ∀ v w : E4,
      (gout).tensor j ((capToCylinder[i,j]) z) (T v) (T w) = (gin).tensor i z v w) ∧
    0 < T.symm.toLinearMap.det ∧
    (∀ y ∈ (cylinderToCap[i,j]).source, fderiv ℝ (cylinderToCap[i,j]) y = T.symm.toContinuousLinearMap) ∧
    (∀ y ∈ (cylinderToCap[i,j]).source, ∀ v w : E4,
      (gin).tensor i ((cylinderToCap[i,j]) y) (T.symm v) (T.symm w) = (gout).tensor j y v w) := by
  letI := CS
  intro p hp
  have hc := matched_charts x d n hn S hS anchor B p hp
  k036_done extend_matched_charts (𝓡 4) (J) (C) (D) (F)
    (gin).tensor (gout).tensor p hc

#print axioms matched_charts
#print axioms matched_charts_inverse

end Outgoing


end Knot036.Back
end
