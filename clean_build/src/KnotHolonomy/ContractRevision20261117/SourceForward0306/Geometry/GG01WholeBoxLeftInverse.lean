import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01OutgoingDeckReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01IncomingExistence
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001
open GG25Canonical GP01 GG13
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (C : AdaptedNormalChart G)
open GG17 GG13CoverNative
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
variable (n : ℕ) (hn : 0<n)
open SourceActualSeifertCap SourceActualCapCyclicCover
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceCapBranchedTopology
def punctAxisPosting {a : axisPlane} {R : ℝ}
    (m : C(Metric.ball a R × puncturedNativeDisk R,EitherFilled x d n)) := ∀ q,
  origPunctPos q∈uniformizingSource G n C ∧ uniformizingMap G n C (origPunctPos q)=collarBase x d n G (m q)
theorem origPunctPos_continuous {a : axisPlane} {R : ℝ} : Continuous (origPunctPos (a:=a) (R:=R))  := by
  change Continuous (fun q : Metric.ball a R × puncturedNativeDisk R=>q.1.val.val+normalInclusion q.2.val)
  exact (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).add (normalInclusion.continuous.comp (continuous_subtype_val.comp continuous_snd))
include hn in
theorem leftInverse_at_posted (a : axisPlane) (R : ℝ)
    (m : C(Metric.ball a R × puncturedNativeDisk R,EitherFilled x d n)) (hm : punctAxisPosting x d G C n m)
    (q : Metric.ball a R × puncturedNativeDisk R) :
    ∃ J : EitherFilled x d n→Model 4, ContinuousAt J (m q) ∧
      (∀ᶠ y in 𝓝 (m q),J y∈OffAxisSource (G:=G) n C ∧ uniformizingMap G n C (J y)=collarBase x d n G y) ∧
      ∀ᶠ w in 𝓝 q,J (m w)=origPunctPos w := by
  let z : MatchedFull x d n G C := ⟨(m q,origPunctPos q),hm q⟩
  have hp : ¬eitherBranch x d n z.val.1 := by
    intro e
    have h := (matchedBranch x d n G C z).mp e
    exact q.2.property.1 ((join_normproj (q.1.val,q.2.val)).symm.trans h)
  obtain ⟨J,hJ,cJ,ps,un⟩ := actualSeam_selectedGerm x d n G C hn z hp
  refine ⟨J,cJ,ps,?_⟩
  filter_upwards [(origPunctPos_continuous (a:=a) (R:=R)).continuousAt.tendsto.eventually un] with w hw
  exact hw (m w) (hm w).2
include hn in
theorem actualTwoSidePostedLeftInverse (side : Bool) (a : axisPlane) (ha : a.val∈C.chart.source)
    (hp : C.chart a.val∈range (originalCollarAmbient x d G side)) :
    ∃ R : ℝ, 0<R ∧ ∃ m : C(Metric.ball a R × puncturedNativeDisk R,EitherFilled x d n),
      punctAxisPosting x d G C n m ∧
      (∀ q,match side,m q with | true,.inl _ => True | false,.inr _ => True | _,_ => False) ∧
      ∀ q, ∃ J : EitherFilled x d n→Model 4, ContinuousAt J (m q) ∧
        (∀ᶠ y in 𝓝 (m q),J y∈OffAxisSource (G:=G) n C ∧ uniformizingMap G n C (J y)=collarBase x d n G y) ∧
        ∀ᶠ w in 𝓝 q,J (m w)=origPunctPos w := by
  cases side
  · obtain ⟨R,hR,v,s,L,hL,_⟩ := incomingOriginalUniqueSheet x d G C n hn a ha hp
    have ci : Continuous (incDiskBox (a:=a) (R:=R)) := continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
    let m : C(Metric.ball a R × puncturedNativeDisk R,EitherFilled x d n) := ⟨fun q=>Sum.inr (L (incDiskBox q)),continuous_inr.comp (L.continuous.comp ci)⟩
    have post : punctAxisPosting x d G C n m := fun q=> ⟨(hL.2 _).1,(hL.2 _).2.1.symm⟩
    exact ⟨R,hR,m,post,fun _=>True.intro,leftInverse_at_posted x d G C n hn a R m post⟩
  · obtain ⟨R,hR,k,hk⟩ := actualOriginalSeamBox x d G C true a ha hp
    obtain ⟨H,hH⟩ := outgoingBoxProjection x d G k (fun q=>(hk q).2.2)
    let z := polarPoint (R/2,0)
    have hz : ‖z‖=R/2 := by rw [show z=polarPoint (R/2,0) from rfl,polarPoint_norm,abs_of_pos (half_pos hR)]
    let v : puncturedNativeDisk R := ⟨z,norm_pos_iff.mp (hz ▸ half_pos hR),hz ▸ half_lt_self hR⟩
    let A : Metric.ball a R := ⟨a,Metric.mem_ball_self hR⟩
    obtain ⟨s,es⟩ := capCyclicCoverProjection_surjective x d n (H (A,nativeDiskCover n R v))
    obtain ⟨L,el,pl⟩ := actualCapParametricDisk x d a R hR n R H v s es
    let src := Metric.ball a R × puncturedNativeDisk R
    let K (q : src) := k (boxPower n (incDiskBox q))
    have ci : Continuous (incDiskBox (a:=a) (R:=R)) := continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
    have cK : Continuous K := k.continuous.comp ((boxPower_continuous n).comp ci)
    have e (q : src) : (capProj x d n (L q)).val.val=(capAttachmentCapPoint x d (K q)).val := by
      rw [pl]; exact hH _
    let O (q : src) : ActualOutgoingFilledSeam x d n := ⟨(K q,capCoverInclusion x d n (L q)),e q⟩
    have cO : Continuous O := (cK.prodMk ((capCoverInclusion_continuous x d n).comp L.continuous)).subtype_mk _
    let m : C(src,EitherFilled x d n) := ⟨fun q=>Sum.inl (O q),continuous_inl.comp cO⟩
    have post : punctAxisPosting x d G C n m := by
      intro q
      change normalUniformizingCoordinates n (axisBoxJoin (q.1.val,q.2.val))∈C.chart.source ∧
        C.chart (normalUniformizingCoordinates n (axisBoxJoin (q.1.val,q.2.val)))=originalCollarAmbient x d G true (K q)
      rw [join_cov]
      exact ⟨(hk (boxPower n (incDiskBox q))).1,(hk (boxPower n (incDiskBox q))).2.1.symm⟩
    exact ⟨R,hR,m,post,fun _=>True.intro,leftInverse_at_posted x d G C n hn a R m post⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualTwoSidePostedLeftInverse
