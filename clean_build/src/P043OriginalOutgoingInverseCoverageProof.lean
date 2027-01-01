import P043OriginalOutgoingInverseNormalProof
import P043OriginalOutgoingInverseRegularProof
import P043OriginalOutgoingInverseSupportProof

set_option linter.unusedSectionVars false
/-! Preserved helper: P043SourceInverseAssembly03. -/
section P043SourceLocalInverseAssemblyPart1

set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Literal source/inverse helper assembly; original file scopes are isolated below. -/

/-! Original helper P043OriginalOutgoingInverseCoverage; exact post-import bytes follow. -/
section SourceAssemblyPart4

/-! Complete local coverage of the outgoing inverse SOURCE on the
unchanged original atlas: genuine regular physical inverses, retargeted
full normal lifts at every branch point, and zero outside actual support. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingInverseCoverage
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261125.P003 BoundaryConnectionRestriction
open BoundaryNativeEndFullChart BoundaryFullNativeCover
open Geometry.GG13 Geometry.GG14 Geometry.GG16 Geometry.GG25Axis
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037ActualNative P037ActualProductDeck P037SameWitness
open P043RotationNativeCoordinates P043RotationPhysicalCutoff
open P043OriginalOutgoingInverseGeometry P043OriginalOutgoingInverseSupport
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036LocalSmoothDescent KnotHolonomy.P036NativeLocalSmoothPullback
open KnotHolonomy.P036NativeChartGlobalization KnotHolonomy.P043OriginalEndReferenceTransport
open KnotHolonomy.P043OriginalFullEndLift
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG25Canonical (axisPlane)
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S) (anchor : Circle)
  (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "Y" => OutgoingBoundary x d n
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : T2Space Y := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local notation "J" => OutgoingNativeProductModel
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "base" => outgoingCylinderFiniteDiffeomorph x d n hn
variable {r : ℕ} (s : OrderedCore x d S hS hAb anchor (OutgoingNativeProductModel) (P043OutgoingCylinderAtlas.oldCharts x d n hn) (P043OutgoingCylinderAtlas.oldCharts_cover x d n hn) r)
  (hs : OrderedSigned x d S hS hAb anchor D26 (OutgoingNativeProductModel) (P043OutgoingCylinderAtlas.oldCharts x d n hn) (P043OutgoingCylinderAtlas.oldCharts_cover x d n hn) (outgoingCylinderFiniteDiffeomorph x d n hn) s)
local notation "T" => P043OriginalOutgoingInverseTensor.tensor x d n S hS hAb anchor hn w.B s
local notation "K" => supportSet x d n S hS hAb anchor hn s
local notation "A" => originalNativeAtlas S

theorem regular_lift (q : Complement S.completion) (hq : q.val∈K) :
    ∃p : deep x d n,posting x d n S p=q := by
  obtain ⟨y,t,ht,he⟩ := supportSet_inside x d n S hS hAb anchor hn s q.val hq
  have hyr : y.val.2∉range d.representative := by
    rintro ⟨c,hc⟩
    apply q.property
    refine ⟨endSurfacePoint (d:=d.disk) true t c,?_⟩
    rw [surfaceMap_endSurfacePoint,he]
    exact congrArg (openEndMap (d:=d.disk) true) (Prod.ext hc rfl)
  have ht1 : (1 : ℝ)<t.val :=
    lt_of_lt_of_le (show (1 : ℝ)<2 by norm_num) ht
  let p : deep x d n := ⟨(y,t.val),hyr,ht1⟩
  refine ⟨p,?_⟩
  apply Subtype.ext
  change (P043OriginalOutgoingCylinderTensor.point x d n S (activePoint x d n p)).val=q.val
  rw [P043OriginalOutgoingCylinderTensor.point_eq_source]
  exact he.symm

set_option maxHeartbeats 2400000 in
include pos hs in
private theorem p043OutgoingCoverageOrdinaryNonempty (q : Complement S.completion) (z : Model 4)
    (hz : z∈(A).domain (.inr q)) (hp : (A).projection (.inr q) z∈K) :
    Nonempty (LocalSmoothData ((A).domain (.inr q)) (originalNativeOffAxisSet S (.inr q))
      (rawNativeReading S T (.inr q)) z) := by
  classical
  let q0 := originalRegularPoint S q z
  obtain ⟨p,hp0⟩ := regular_lift x d n S hS hAb anchor hn s q0 hp
  let D := P043OriginalOutgoingInverseCharts.cylinderChart x d n S hS hn anchor w.B p
  have hd : D p.val=q0 := by
    rw [P043OriginalOutgoingInverseCharts.cylinderChart_read x d n S hS hn anchor w.B p p.val
      (P043OriginalOutgoingInverseCharts.cylinderChart_mem x d n S hS hn anchor w.B p)]
    have hi : (P043OriginalOutgoingInverseCharts.inclusion x d n p).symm p.val=p :=
      (P043OriginalOutgoingInverseCharts.inclusion x d n p).left_inv (mem_univ p)
    rw [hi]
    exact hp0
  have hcenter := P043OriginalRegularPushforwardLocal.change_center x d S J D q z hz p.val
    (P043OriginalOutgoingInverseCharts.cylinderChart_mem x d n S hS hn anchor w.B p) hd
  exact ⟨P043OriginalOutgoingInverseRegular.localData x d n S hS hAb pos anchor hn w.B D26 s hs
    p q z hcenter⟩

include pos hs in
def ordinaryData (q : Complement S.completion) (z : Model 4)
    (hz : z∈(A).domain (.inr q)) (hp : (A).projection (.inr q) z∈K) :
    LocalSmoothData ((A).domain (.inr q)) (originalNativeOffAxisSet S (.inr q))
      (rawNativeReading S T (.inr q)) z := @Classical.choice
  (LocalSmoothData ((A).domain (.inr q)) (originalNativeOffAxisSet S (.inr q))
    (rawNativeReading S T (.inr q)) z)
  (p043OutgoingCoverageOrdinaryNonempty x d n S hS hAb pos anchor hn w D26 s hs q z hz hp)

include pos hs in
def offAxisData (j : OriginalNativeChart S) (z : OriginalNativeOffAxis S j)
    (hp : (A).projection j z.val∈K) :
    LocalSmoothData ((A).domain j) (originalNativeOffAxisSet S j) (rawNativeReading S T j) z.val := by
  let q := originalNativePoint S j z
  let y := regularCenter S q
  have he : (A).projection j z.val=(A).projection (.inr q) y :=
    (congrArg Subtype.val (regularCenter_point S q)).symm
  have hq : (A).projection (.inr q) y∈K := he ▸ hp
  exact P043OriginalLocalDataTransfer.atSamePoint S T j (.inr q) z.val y z.property.1
    (regularCenter_mem S q) he
    (ordinaryData x d n S hS hAb pos anchor hn w D26 s hs q y (regularCenter_mem S q) hq)

set_option maxHeartbeats 9600000 in
include pos hs in
private theorem p043OutgoingCoverageAxisNonempty (p : Completion.Surface d.disk) (z : Model 4)
    (hz : z∈(A).domain (.inl p)) (hz0 : normalProjection z=0)
    (hp : (A).projection (.inl p) z∈K) :
    Nonempty (LocalSmoothData ((A).domain (.inl p)) (originalNativeOffAxisSet S (.inl p))
      (rawNativeReading S T (.inl p)) z) := by
  classical
  obtain ⟨y,t,ht,he⟩ := supportSet_inside x d n S hS hAb anchor hn s
    ((A).projection (.inl p) z) hp
  change uniformizingMap S.completion n (S.atlas.charts p).chart z=
    openEndMap (d:=d.disk) true (y.val.2,t) at he
  have ht1 : 1<t.val := by linarith
  have hyk : y.val.2∈range d.representative := by
    by_contra hyr
    let p0 : deep x d n := ⟨(y,t.val),hyr,ht1⟩
    have hp0 : (posting x d n S p0).val=uniformizingMap S.completion n (S.atlas.charts p).chart z := by
      change (P043OriginalOutgoingCylinderTensor.point x d n S (activePoint x d n p0)).val=_
      rw [P043OriginalOutgoingCylinderTensor.point_eq_source]
      exact he.symm
    have hoff : z∈OffAxisSource n (S.atlas.charts p).chart :=
      ⟨hz,by rw [←hp0];exact (posting x d n S p0).property⟩
    exact ((originalOffAxis_iff_normalProjection_ne_zero S.bundle (S.atlas.charts p)).mp hoff).2 hz0
  obtain ⟨c,hc⟩ := hyk
  obtain ⟨p1,L,hL,hdeep⟩ := P043OriginalOutgoingBandParameter.all_time_axis
    x d n S hn hS anchor w y c hc.symm t ht1
  have hphys : uniformizingMap S.completion n (S.atlas.charts p).chart z=
      fullEndTubePoint (d:=d.disk) true (BoundaryActualNormalIsometry.axisBasePoint (c,t)) := by
    rw [he]
    simp only [fullEndTubePoint,BoundaryActualNormalIsometry.axisBasePoint,KnotHolonomy.Family.KnotTubeMap.tubeMap_zero]
    exact congrArg (openEndMap (d:=d.disk) true) (Prod.ext hc.symm rfl)
  have htarget : fullEndTubePoint (d:=d.disk) true (BoundaryActualNormalIsometry.axisBasePoint (c,t))∈
      (S.atlas.charts p).chart.chart.target :=
    hphys ▸ (S.atlas.charts p).chart.chart.map_source hz
  let L' := atChartTime L hS y t ht1 c hL hc.symm t ht1 p htarget
  have hcenter : (y,t.val)∈L'.chart.source :=
    atChartTime_center L hS y t ht1 c hL hc.symm t ht1 p htarget
  have hvalue : L'.chart (y,t.val)=z :=
    atChartTime_value L hS y t ht1 c hL hc.symm t ht1 p htarget z hz hz0 hphys
  let a : axisPlane := ⟨z,hz0⟩
  have ha : a.val∈actualStrictTail S p := by
    refine ⟨hz,?_⟩
    change 1<actualAttachedTime d.disk (uniformizingMap S.completion n (S.atlas.charts p).chart z)
    rw [he,actualAttachedTime_openEnd_all]
    exact ht1
  have hLa : a.val∈L'.chart.target := by
    change z∈L'.chart.target
    exact (congrArg (fun q : Model 4 => q∈L'.chart.target) hvalue).mp
      (L'.chart.map_source hcenter)
  exact ⟨P043OriginalOutgoingInverseNormal.localData x d n S hS hAb pos anchor hn w.B D26 s hs
    p L' a ha hLa⟩

include pos hs in
def axisData (p : Completion.Surface d.disk) (z : Model 4)
    (hz : z∈(A).domain (.inl p)) (hz0 : normalProjection z=0)
    (hp : (A).projection (.inl p) z∈K) :
    LocalSmoothData ((A).domain (.inl p)) (originalNativeOffAxisSet S (.inl p))
      (rawNativeReading S T (.inl p)) z := @Classical.choice
  (LocalSmoothData ((A).domain (.inl p)) (originalNativeOffAxisSet S (.inl p))
    (rawNativeReading S T (.inl p)) z)
  (p043OutgoingCoverageAxisNonempty x d n S hS hAb pos anchor hn w D26 s hs p z hz hz0 hp)

include pos hs in
def localData : P043RotationOriginalLocalCore.LocalData S T := by
  classical
  letI : T2Space (Completion.Ambient d.disk) := S.completion.ambientT2
  intro j z hz
  by_cases hp : (A).projection j z∈K
  · cases j with
    | inr q => exact ⟨ordinaryData x d n S hS hAb pos anchor hn w D26 s hs q z hz hp⟩
    | inl p =>
      by_cases hz0 : normalProjection z=0
      · exact ⟨axisData x d n S hS hAb pos anchor hn w D26 s hs p z hz hz0 hp⟩
      · have hoff := (originalOffAxis_iff_normalProjection_ne_zero S.bundle (S.atlas.charts p)).mpr ⟨hz,hz0⟩
        exact ⟨offAxisData x d n S hS hAb pos anchor hn w D26 s hs (.inl p) ⟨z,hoff⟩ hp⟩
  · exact ⟨zeroLocalData S T K (supportSet_compact x d n S hS hAb anchor hn s).isClosed
      (tensor_zero x d n S hS hAb anchor hn w.B s) j z hz hp⟩

#print axioms regular_lift
#print axioms localData
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingInverseCoverage

end
end SourceAssemblyPart4

/-! Original helper P043OriginalOutgoingInverseCore; exact post-import bytes follow. -/
section SourceAssemblyPart5

/-! Full original SOURCE inverse core of the outgoing physical end.
The actual descended tensor is extended through every original normal
axis using the proved local models and its literal compact support. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingInverseCore
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037ActualNative P037ActualProductDeck P037SameWitness
open P043RotationNativeCoordinates P043OriginalOutgoingInverseSupport
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S) (anchor : Circle)
  (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "Y" => OutgoingBoundary x d n
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : T2Space Y := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local notation "J" => OutgoingNativeProductModel
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "base" => outgoingCylinderFiniteDiffeomorph x d n hn
variable {r : ℕ}
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) r)
  (s : OrderedCore x d S hS hAb anchor (OutgoingNativeProductModel) (P043OutgoingCylinderAtlas.oldCharts x d n hn) (P043OutgoingCylinderAtlas.oldCharts_cover x d n hn) r)
  (hs : OrderedSigned x d S hS hAb anchor D26 (OutgoingNativeProductModel) (P043OutgoingCylinderAtlas.oldCharts x d n hn) (P043OutgoingCylinderAtlas.oldCharts_cover x d n hn) (outgoingCylinderFiniteDiffeomorph x d n hn) s)
local notation "T" => P043OriginalOutgoingInverseTensor.tensor x d n S hS hAb anchor hn w.B s
local notation "K" => supportSet x d n S hS hAb anchor hn s

def core : OriginalCore S r R :=
  P043RotationOriginalLocalCore.core S T
    (P043OriginalOutgoingInverseCoverage.localData x d n S hS hAb pos anchor hn w D26 s hs)
    K (supportSet_compact x d n S hS hAb anchor hn s)
    (tensor_zero x d n S hS hAb anchor hn w.B s) R

theorem core_physical :
    physicalTensor S R (core x d n S hS hAb pos anchor hn w D26 R s hs)=T :=
  P043RotationOriginalLocalCore.core_physical S T
    (P043OriginalOutgoingInverseCoverage.localData x d n S hS hAb pos anchor hn w D26 s hs)
    K (supportSet_compact x d n S hS hAb anchor hn s)
    (tensor_zero x d n S hS hAb anchor hn w.B s) R

theorem core_read (j : OriginalNativeChart S) (z : OriginalNativeOffAxis S j)
    (v : Fin r→Model 4) :
    (core x d n S hS hAb pos anchor hn w D26 R s hs).val j z.val v=nativeRead S T j z v :=
  P043RotationOriginalLocalCore.core_read S T
    (P043OriginalOutgoingInverseCoverage.localData x d n S hS hAb pos anchor hn w D26 s hs)
    K (supportSet_compact x d n S hS hAb anchor hn s)
    (tensor_zero x d n S hS hAb anchor hn w.B s) R j z v

#print axioms core
#print axioms core_physical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingInverseCore

end
end SourceAssemblyPart5


end P043SourceLocalInverseAssemblyPart1
