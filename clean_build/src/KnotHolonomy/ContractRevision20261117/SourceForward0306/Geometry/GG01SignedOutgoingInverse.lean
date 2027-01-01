import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01NativeTraceFinal
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01OutgoingFibreBijection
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
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) 
open GG17 GG13CoverNative
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
variable (n : ℕ) (hn : 0<n)
open SourceActualSeifertCap SourceActualCapCyclicCover
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceNativeDiskPositiveLift SourceActualCapPositiveDeck SourceActualCapCyclicFibers
open SourceCapPointMeridianCharacter SourceCapBranchedTopology
universe u
open ASDNormalConventions
variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hPositive : PositiveNormalConvention S) (p : Completion.Surface d.disk)
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p).chart
local notation "G" => S.completion
include hn hS hPositive in
theorem actualOutgoingSignedInverse (a : axisPlane) (ha : a.val∈(C).chart.source)
    (hp : (C).chart a.val∈range (originalCollarAmbient x d G true)) :
    ∃ R : ℝ, ∃ hr : 0<R,
    ∃ H : C(Metric.ball a R × puncturedNativeDisk R,SourceCapComplement x d),
    ∃ k : C(Metric.ball a R × fullDisk R,UnitS3 × capAttachmentTimeOpen x d),
    ∃ L : C(Metric.ball a R × puncturedNativeDisk R,CapCyclicComplementCover x d n),
    ∃ m : C(Metric.ball a R × puncturedNativeDisk R,EitherFilled x d n),
     (∀ q,(H q).val.val=(capAttachmentCapPoint x d (k (incDiskBox q))).val) ∧
     (∀ q,capProj x d n (L q)= H (q.1,nativeDiskCover n R q.2)) ∧
     (∀ q,∃ s : ActualOutgoingFilledSeam x d n,m q=Sum.inl s ∧ s.val.2=capCoverInclusion x d n (L q)) ∧
     punctAxisPosting x d G C n m ∧ IsOpenMap m ∧
     (∀ q,L (origPositive n q)=capPositiveDeck x d n (L q)) ∧ Topology.IsOpenEmbedding m := by
  obtain ⟨R,hR,k,hk⟩ := actualOriginalSeamBox x d G C true a ha hp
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
    change normalUniformizingCoordinates n (axisBoxJoin (q.1.val,q.2.val))∈(C).chart.source ∧
      (C).chart (normalUniformizingCoordinates n (axisBoxJoin (q.1.val,q.2.val)))=originalCollarAmbient x d G true (K q)
    rw [join_cov]
    exact ⟨(hk (boxPower n (incDiskBox q))).1,(hk (boxPower n (incDiskBox q))).2.1.symm⟩
  refine ⟨R,hR,H,k,L,m,hH,pl,fun q=>⟨O q,rfl,rfl⟩,post,postedWholeBox_open x d G C n hn a R m post,?_⟩
  obtain ⟨u,link⟩ := actualPositiveTrace_one x d n S hS hPositive p hn a ha hp hR k H (fun q=>(hk (incDiskBox q)).2.1) hH
  have plus := (outgoingGlobalDeck_iff_seed x d n hn a R k L e u).mpr (outgoingPositiveSeed_of_actualLink x d n hn H L pl u link)
  refine ⟨plus,(postedWholeBox_embedding_iff x d G C n hn a R m post).mpr ?_⟩
  intro b v w ew em
  obtain ⟨E,he⟩ := outgoingFibreBijection x d n hn H L pl plus b v
  let u₁ : nativeDiskCover n R ⁻¹' {nativeDiskCover n R v} := ⟨v,rfl⟩
  let u₂ : nativeDiskCover n R ⁻¹' {nativeDiskCover n R v} := ⟨w,ew.symm⟩
  have eo := Sum.inl.inj em
  have ecap := congrArg (fun s : ActualOutgoingFilledSeam x d n=>s.val.2) eo
  have eL : L (b,v)=L (b,w) := (capCoverInclusion_isOpenEmbedding x d n).injective ecap
  exact congrArg Subtype.val (E.injective (Subtype.ext ((he u₁).trans (eL.trans (he u₂).symm))))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualOutgoingSignedInverse
