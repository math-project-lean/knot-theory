import P043RotationPostedGlue
import P043RotationPhysicalCutoff
import P037IncomingCapSmoothAction

/-! The literal same-Q cutoff on the entire original incoming auxiliary
cap, glued through its actual cap and full signed tail postings. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingCapCutoff
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open GG39bOriginalNative GG39bOriginalTails GG39bOriginalNativeProduct GG39bOriginalBounded
open GG39bOriginalEnds GG39bNativeCapScalar GG39bOriginalSeam
open Geometry.GG41Original Geometry.GG41Product
open P037IncomingAuxiliary P037IncomingGeometry P037IncomingShort
open P043RotationPhysicalCutoff
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "L" => shortCapPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "R" => shortTailPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le

def interior : incomingCapBall→ℝ := thetaC x d n S hn anchor B ∘ incomingProjection x d n S

def tail (q : ShortTail B.gamma) : ℝ := incomingCutoff x d n S hn anchor B (q.1,2-q.2.val)

theorem interior_smooth : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (interior x d n S hn anchor B) :=
  incoming_smooth x d n S hn anchor B _ (thetaCutoff x d n S hn B.D _).smooth

theorem tail_smooth : ContMDiff SphereTimeModel 𝓘(ℝ) ∞ (tail x d n S hn anchor B) := by
  have ht : ContMDiff SphereTimeModel 𝓘(ℝ) ∞ (fun q : ShortTail B.gamma=>q.2.val) :=
    (contMDiff_subtype_val (U:=shortTime B.gamma)).comp contMDiff_snd
  exact (incomingCutoff_smooth x d n S hn anchor B).comp
    (contMDiff_fst.prodMk (contMDiff_const.sub ht))

theorem match_values (p : incomingCapBall) (q : ShortTail B.gamma)
    (hpq : (L) p=(R) q) : interior x d n S hn anchor B p=tail x d n S hn anchor B q := by
  change capPoint x d p=tailPoint x d (tailInclusion x d B.gamma B.gamma_lt_width.le q) at hpq
  obtain ⟨a,ha,ht⟩ := (cap_tail_exact x d p _).mp hpq
  subst p
  have hb := congrArg Prod.fst ht
  have hc := congrArg (fun t : ActualIncomingTail x d=>t.2.val) ht
  change a.1=q.1 at hb
  change -a.2.val=q.2.val at hc
  have he : (q.1,2-q.2.val)=(a.1,(capAttachmentShift x d a.2).val) := by
    apply Prod.ext hb.symm
    change 2-q.2.val=2+a.2.val
    linarith
  change thetaC x d n S hn anchor B (incomingCollarProjection x d n S a)=
    incomingCutoff x d n S hn anchor B (q.1,2-q.2.val)
  rw [he,incomingCutoff_exact x d n S hn anchor B (a.1,capAttachmentShift x d a.2),
    incoming_copy]
  change (thetaCutoff x d n S hn B.D _).scalar
    (copy x d n S (incomingAttachmentOriginalPoint x d S.completion
      (SourceActualIncomingBallNative001.incomingNativeSphereMap n a.1,a.2)))=_
  exact (originalCutoff_at_retained x d n S hn B.D _
    (incomingAttachmentOriginalPoint x d S.completion
      (SourceActualIncomingBallNative001.incomingNativeSphereMap n a.1,a.2))).symm

theorem postings_cover : (L).target∪(R).target=univ := by
  have hL : (L).target=range (capPoint x d) := by
    rw [←(L).image_source_eq_target,shortCapPosting_source]
    rw [Set.image_univ]
    rfl
  have hR : (R).target=range (shortTailPoint x d B.gamma B.gamma_lt_width.le) := by
    rw [←(R).image_source_eq_target,shortTailPosting_source]
    rw [Set.image_univ]
    rfl
  rw [hL,hR]
  exact cap_shortTail_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le

def theta : ActualIncomingNativeCap x d→ℝ := by
  letI := CS
  exact KnotHolonomy.P043RotationPostedGlue.value (𝓡 4) (𝓡 4) SphereTimeModel L R
    (interior x d n S hn anchor B) (tail x d n S hn anchor B)

theorem theta_cap (p : incomingCapBall) :
    theta x d n S hn anchor B (capPoint x d p)=interior x d n S hn anchor B p := by
  letI := CS
  exact KnotHolonomy.P043RotationPostedGlue.value_left (𝓡 4) (𝓡 4) SphereTimeModel L R
    (shortCapPosting_source x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (interior x d n S hn anchor B) (tail x d n S hn anchor B) p

theorem theta_tail (q : ShortTail B.gamma) :
    theta x d n S hn anchor B (shortTailPoint x d B.gamma B.gamma_lt_width.le q)=
      incomingCutoff x d n S hn anchor B (q.1,2-q.2.val) := by
  letI := CS
  exact KnotHolonomy.P043RotationPostedGlue.value_right (𝓡 4) (𝓡 4) SphereTimeModel L R
    (shortCapPosting_source x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (shortTailPosting_source x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (interior x d n S hn anchor B) (tail x d n S hn anchor B)
    (match_values x d n S hn anchor B) q

theorem theta_smooth : letI := CS; ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (theta x d n S hn anchor B) := by
  letI := CS
  exact KnotHolonomy.P043RotationPostedGlue.smooth (𝓡 4) (𝓡 4) SphereTimeModel L R
    (shortCapPosting_source x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (shortTailPosting_source x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (postings_cover x d n S hn anchor B)
    (interior x d n S hn anchor B) (tail x d n S hn anchor B)
    (match_values x d n S hn anchor B)
    (interior_smooth x d n S hn anchor B) (tail_smooth x d n S hn anchor B)

def f := entryF ∘ theta x d n S hn anchor B
def g := entryG ∘ theta x d n S hn anchor B

theorem f_cap (p : incomingCapBall) :
    f x d n S hn anchor B (capPoint x d p)=
      fC x d n S hn anchor B (incomingProjection x d n S p) :=
  congrArg entryF (theta_cap x d n S hn anchor B p)

theorem g_cap (p : incomingCapBall) :
    g x d n S hn anchor B (capPoint x d p)=
      gC x d n S hn anchor B (incomingProjection x d n S p) :=
  congrArg entryG (theta_cap x d n S hn anchor B p)

theorem f_tail (q : ShortTail B.gamma) :
    f x d n S hn anchor B (shortTailPoint x d B.gamma B.gamma_lt_width.le q)=
      fIncoming x d n S hn anchor B (q.1,2-q.2.val) :=
  congrArg entryF (theta_tail x d n S hn anchor B q)

theorem g_tail (q : ShortTail B.gamma) :
    g x d n S hn anchor B (shortTailPoint x d B.gamma B.gamma_lt_width.le q)=
      gIncoming x d n S hn anchor B (q.1,2-q.2.val) :=
  congrArg entryG (theta_tail x d n S hn anchor B q)

theorem circle (p : ActualIncomingNativeCap x d) :
    f x d n S hn anchor B p^2+g x d n S hn anchor B p^2=1 := entry_circle _

theorem f_smooth : letI := CS; ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (f x d n S hn anchor B) := by
  letI := CS
  exact entryF_smooth.contMDiff.comp (theta_smooth x d n S hn anchor B)
theorem g_smooth : letI := CS; ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (g x d n S hn anchor B) := by
  letI := CS
  exact entryG_smooth.contMDiff.comp (theta_smooth x d n S hn anchor B)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingCapCutoff
