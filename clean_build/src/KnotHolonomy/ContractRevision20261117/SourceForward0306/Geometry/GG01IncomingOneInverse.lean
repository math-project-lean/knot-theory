import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01IncomingChartRestriction
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01OpenAndFibre
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01OriginalBoxReturn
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
include hn in
theorem actualIncomingOpenEmbedding (a : axisPlane) (ha : a.val∈C.chart.source)
    (hp : C.chart a.val∈range (originalCollarAmbient x d G false)) :
    ∃ r : ℝ, 0<r ∧ ∃ m : C(Metric.ball a r × puncturedNativeDisk r,EitherFilled x d n),
      (∀ q,∃ z : IncomingNativeFilledSeam x d n,m q=Sum.inr z) ∧ punctAxisPosting x d G C n m ∧
      Topology.IsOpenEmbedding m := by
  obtain ⟨R,hR,_,_,F,hF,_⟩ := incomingOriginalUniqueSheet x d G C n hn a ha hp
  let q₀ := boxCenter a hR
  let s₀ := F q₀
  let p := s₀.val.1
  have q0axis : s₀.val.2=0 := (hF.2 q₀).2.2.mpr rfl
  let c := (incomingSplit x d n s₀).1
  have e0 : incomingSplit x d n s₀=(c,0) := Prod.ext rfl q0axis
  have ec : incomingCapAmbient x d p=c.val := by
    have H := incomingSplit_proj x d n s₀
    rw [e0] at H; simpa [unkJoin,coverMap,p] using H.symm
  have op : originalCollarAmbient x d G false p∈C.chart.target := by
    rw [show originalCollarAmbient x d G false p=_ from (hF.2 q₀).2.1]
    exact C.chart.map_source (hF.2 q₀).1
  obtain ⟨t,ht,k,kcap,H⟩ := actualIncomingReverseLift x d G C n hn c p ec op
  obtain ⟨r,hr,le,η,hη⟩ := incomingRestrict x d n a R hR F c e0 t ht
  let F' (q : axisBox a r) := F (boxIncl le q)
  have cF : Continuous F' := F.continuous.comp (boxIncl_cont le)
  have kη (q) : k (unkCov n (η q))=(F' q).val.1 := by
    apply (incomingCap_embedding x d).injective
    rw [kcap]; change unkJoin ((η q).1.val,coverMap n (η q).2.val)=_
    rw [(hη q).1,(hη q).2]; exact incomingSplit_proj x d n _
  have posting (q) : originalCollarAmbient x d G false (k (unkCov n (η q)))=uniformizingMap G n C (originalBoxPos q) := by
    rw [kη]; exact (hF.2 (boxIncl le q)).2.1
  let zv := polarPoint (r/2,0)
  have hnorm : ‖zv‖=r/2 := by rw [show zv=polarPoint (r/2,0) from rfl,polarPoint_norm,abs_of_pos (half_pos hr)]
  let v : puncturedNativeDisk r := ⟨zv,norm_pos_iff.mp (hnorm ▸ half_pos hr),hnorm ▸ half_lt_self hr⟩
  let b : Metric.ball a r := ⟨a,Metric.mem_ball_self hr⟩
  let q : axisBox a r := (b,capDiskIncl v)
  let w : puncturedNativeDisk t := ⟨(η q).2.val,by
    intro hz
    have e : (F' q).val.2=0 := (hη q).2.symm.trans hz
    exact v.property.1 ((hF.2 _).2.2.mp e), (η q).2.property⟩
  obtain ⟨J,J0,hJ⟩ := H (η q).1 w (originalBoxPos q) (hF.2 (boxIncl le q)).1 (posting q).symm
  let K := J.comp η
  have phys (u) : uniformizingMap G n C (K u)=uniformizingMap G n C (originalBoxPos u) :=
    ((hJ (η u)).2.1).trans (posting u)
  have ret := originalBoxReturn x d G C n hn a r K (fun u=>(hF.2 (boxIncl le u)).1) (fun u=>(hJ (η u)).1) phys (b,v) J0
  let Z := Metric.ball a r × puncturedNativeDisk r
  let m : C(Z,EitherFilled x d n) := ⟨fun u=>Sum.inr (F' (incDiskBox u)),continuous_inr.comp (cF.comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))⟩
  have post : punctAxisPosting x d G C n m := fun u=> ⟨(hF.2 (boxIncl le (incDiskBox u))).1,(hF.2 (boxIncl le (incDiskBox u))).2.1.symm⟩
  have inj : Injective m := by
    intro u v eq
    have ef : F' (incDiskBox u)=F' (incDiskBox v) := Sum.inr.inj eq
    have eη : η (incDiskBox u)=η (incDiskBox v) := by
      apply Prod.ext; · apply Subtype.ext; exact ((hη _).1.trans ((congrArg (fun s=> (incomingSplit x d n s).1) ef).trans (hη _).1.symm))
      · apply Subtype.ext; exact ((hη _).2.trans ((congrArg (fun s=> (incomingSplit x d n s).2) ef).trans (hη _).2.symm))
    apply (punctBoxPos_open a r).injective
    exact (ret _).symm.trans ((congrArg J eη).trans (ret _))
  exact ⟨r,hr,m,fun u=>⟨_,rfl⟩,post,.of_continuous_injective_isOpenMap m.continuous inj (postedWholeBox_open x d G C n hn a r m post)⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualIncomingOpenEmbedding
