import P043RotationPostedGlue
import P043RotationPhysicalCutoff
import P037ActualCapPostings
import P037OutgoingOriginalCapCoordinates


/-! The same original compact cutoff on the full actual outgoing cap. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingCapCutoff
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceActualCapSphereRegularity
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open GG39bOriginalNative GG39bOriginalTails GG39bOriginalNativeProduct GG39bOriginalBounded
open GG39bOriginalEnds GG39bNativeCapScalar GG39bOriginalSeam
open Geometry.GG41Original Geometry.GG41Product Geometry.GG41OutgoingPhysicalMeasure Geometry.GG02.Outgoing809
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037Postings P037OutgoingAtlas P037OutgoingOriginalCap
open P043RotationPhysicalCutoff
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n]
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "K" => modelWithCornersEuclideanHalfSpace 4
local notation "J" => OutgoingNativeProductModel
local notation "U" => nativeAuxCapInterior x d n
local notation "Tail" => OutgoingBoundary x d n × gg40SignedTailTime B.gamma
local notation "Neg" => OutgoingBoundary x d n × gg40NegativeTime B.gamma
local notation "L" => outgoingCapPosting x d n hn S anchor B hS
local notation "R" => outgoingTailPosting x d n hn S anchor B hS

def interior : U→ℝ := thetaC x d n S hn anchor B ∘ outgoingProjection x d n S

def tail (q : Tail) : ℝ := outgoingCutoff x d n S hn anchor B (q.1,2-q.2.val)

theorem interior_smooth : ContMDiff K 𝓘(ℝ) ∞ (interior x d n S hn anchor B) :=
  outgoing_smooth x d n S hn anchor B _ (thetaCutoff x d n S hn B.D _).smooth

include hS in
theorem tail_smooth : ContMDiff J 𝓘(ℝ) ∞ (tail x d n S hn anchor B) := by
  have ht : ContMDiff J 𝓘(ℝ) ∞ (fun q : Tail=>q.2.val) :=
    (contMDiff_subtype_val («U»:=gg40SignedTailTime B.gamma)).comp contMDiff_snd
  exact (outgoingCutoff_smooth x d n S hn anchor B hS).comp
    (contMDiff_fst.prodMk (contMDiff_const.sub ht))

theorem interior_negative (q : Neg) :
    interior x d n S hn anchor B (negativeCap x d n hn S anchor B hS q)=
      outgoingCutoff x d n S hn anchor B (q.1,2-q.2.val) := by
  let a : OutgoingProductCollar x d n :=
    (q.1,outgoingSmallTimeToAttachment x d B.gamma B.gamma_lt_width.le
      (actualGG40SignedToRaw x d n hn S anchor B q).2)
  have hp : outgoingProjection x d n S (negativeCap x d n hn S anchor B hS q)=
      outgoingProjection x d n S (outgoingFullPiece x d n a) := by
    apply congrArg (Geometry.GP942.Rescue809.outgoingInclusion x d S.completion)
    apply Subtype.ext
    change (capBranchedProjection x d n (negativeCap x d n hn S anchor B hS q).val).val=
      (capBranchedProjection x d n (outgoingFullProductMap x d n a).val.2).val
    rw [negativeCap_value]
    change (capBranchedProjection x d n
      (outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le
        (actualGG40SignedToRaw x d n hn S anchor B q))).val=_
    rw [outgoingAcceptedProductCap_projection,(outgoingFullProductMap x d n a).property,
      outgoingFullProductMap_parameter]
    rfl
  have ht : (q.1,2-q.2.val)=(a.1,(capAttachmentShift x d a.2).val) := by
    apply Prod.ext rfl
    change 2-q.2.val=2+(-q.2.val)
    ring
  change thetaC x d n S hn anchor B (outgoingProjection x d n S
    (negativeCap x d n hn S anchor B hS q))=_
  rw [hp,outgoing_copy,ht,
    outgoingCutoff_exact x d n S hn anchor B (a.1,capAttachmentShift x d a.2)]
  exact (originalCutoff_at_retained x d n S hn B.D _
    (capAttachmentOriginalPoint x d S.completion (a.1.val.2,a.2))).symm

theorem match_values (p : U) (q : Tail) (hpq : (L) p=(R) q) :
    interior x d n S hn anchor B p=tail x d n S hn anchor B q := by
  change leftInclusion (outgoingActualNativeOverlap x d n hn) p=
    actualGG40SignedTailPosting x d n hn S anchor B q at hpq
  have hneg := actualGG40SignedTailPosting_overlap_negative x d n hn S anchor B q p hpq
  let z : Neg := (q.1,⟨q.2.val,q.2.property,hneg⟩)
  have he : negativeCap x d n hn S anchor B hS z=p := by
    apply Subtype.ext
    rw [negativeCap_value]
    exact actualGG40SignedTailPosting_overlap_exact x d n hn S anchor B q p hpq
  rw [←he]
  exact interior_negative x d n S hn anchor B hS z

theorem postings_cover : (L).target∪(R).target=univ := by
  have hL : (L).target=range (leftInclusion (outgoingActualNativeOverlap x d n hn)) := by
    rw [←(L).image_source_eq_target,outgoingCapPosting_source]
    rw [Set.image_univ]
    rfl
  have hR : (R).target=range (actualGG40SignedTailPosting x d n hn S anchor B) := by
    rw [←(R).image_source_eq_target,outgoingTailPosting_source]
    rw [Set.image_univ]
    rfl
  rw [hL,hR]
  exact actualGG40SignedTailPosting_cover x d n hn S anchor B

def theta : ActualOutgoingAuxiliaryNativeCap x d n hn→ℝ := by
  letI := CS
  exact KnotHolonomy.P043RotationPostedGlue.value 𝓘(ℝ,E4) K J L R
    (interior x d n S hn anchor B) (tail x d n S hn anchor B)

theorem theta_cap (p : U) :
    theta x d n S hn anchor B hS (leftInclusion (outgoingActualNativeOverlap x d n hn) p)=
      interior x d n S hn anchor B p := by
  letI := CS
  exact KnotHolonomy.P043RotationPostedGlue.value_left 𝓘(ℝ,E4) K J L R
    (outgoingCapPosting_source x d n hn S anchor B hS)
    (interior x d n S hn anchor B) (tail x d n S hn anchor B) p

theorem theta_tail (q : Tail) :
    theta x d n S hn anchor B hS (actualGG40SignedTailPosting x d n hn S anchor B q)=
      outgoingCutoff x d n S hn anchor B (q.1,2-q.2.val) := by
  letI := CS
  exact KnotHolonomy.P043RotationPostedGlue.value_right 𝓘(ℝ,E4) K J L R
    (outgoingCapPosting_source x d n hn S anchor B hS)
    (outgoingTailPosting_source x d n hn S anchor B hS)
    (interior x d n S hn anchor B) (tail x d n S hn anchor B)
    (match_values x d n S hn anchor B hS) q

theorem theta_smooth : letI := CS; ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ) ∞ (theta x d n S hn anchor B hS) := by
  letI := CS
  exact KnotHolonomy.P043RotationPostedGlue.smooth 𝓘(ℝ,E4) K J L R
    (outgoingCapPosting_source x d n hn S anchor B hS)
    (outgoingTailPosting_source x d n hn S anchor B hS)
    (postings_cover x d n S hn anchor B hS)
    (interior x d n S hn anchor B) (tail x d n S hn anchor B)
    (match_values x d n S hn anchor B hS)
    (interior_smooth x d n S hn anchor B) (tail_smooth x d n S hn anchor B hS)

def f := entryF ∘ theta x d n S hn anchor B hS
def g := entryG ∘ theta x d n S hn anchor B hS

theorem f_cap (p : U) :
    f x d n S hn anchor B hS (leftInclusion (outgoingActualNativeOverlap x d n hn) p)=
      fC x d n S hn anchor B (outgoingProjection x d n S p) :=
  congrArg entryF (theta_cap x d n S hn anchor B hS p)

theorem g_cap (p : U) :
    g x d n S hn anchor B hS (leftInclusion (outgoingActualNativeOverlap x d n hn) p)=
      gC x d n S hn anchor B (outgoingProjection x d n S p) :=
  congrArg entryG (theta_cap x d n S hn anchor B hS p)

theorem f_tail (q : Tail) :
    f x d n S hn anchor B hS (actualGG40SignedTailPosting x d n hn S anchor B q)=
      fOutgoing x d n S hn anchor B (q.1,2-q.2.val) :=
  congrArg entryF (theta_tail x d n S hn anchor B hS q)

theorem g_tail (q : Tail) :
    g x d n S hn anchor B hS (actualGG40SignedTailPosting x d n hn S anchor B q)=
      gOutgoing x d n S hn anchor B (q.1,2-q.2.val) :=
  congrArg entryG (theta_tail x d n S hn anchor B hS q)

theorem circle (p : ActualOutgoingAuxiliaryNativeCap x d n hn) :
    f x d n S hn anchor B hS p^2+g x d n S hn anchor B hS p^2=1 := entry_circle _
theorem f_smooth : letI := CS; ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ) ∞ (f x d n S hn anchor B hS) := by
  letI := CS
  exact entryF_smooth.contMDiff.comp (theta_smooth x d n S hn anchor B hS)
theorem g_smooth : letI := CS; ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ) ∞ (g x d n S hn anchor B hS) := by
  letI := CS
  exact entryG_smooth.contMDiff.comp (theta_smooth x d n S hn anchor B hS)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingCapCutoff
