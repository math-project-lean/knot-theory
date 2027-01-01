import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01ActualReciprocalGerms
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
theorem postedWholeBox_open (a : axisPlane) (R : ℝ)
    (m : C(Metric.ball a R × puncturedNativeDisk R,EitherFilled x d n)) (post : punctAxisPosting x d G C n m) :
    IsOpenMap m := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨q,hq,rfl⟩
  obtain ⟨I,e,ci,_,ret⟩ := reciprocalGerm_at_posted x d G C n hn a R m post q
  have hu : I (m q)∈U := by rwa [e]
  filter_upwards [ci.preimage_mem_nhds (hU.mem_nhds hu),ret] with z h ez
  exact ⟨I z,h,ez.1⟩
theorem posted_equal_same_fibre (a : axisPlane) (R : ℝ)
    (m : C(Metric.ball a R × puncturedNativeDisk R,EitherFilled x d n)) (post : punctAxisPosting x d G C n m)
    {q w : Metric.ball a R × puncturedNativeDisk R} (eq : m q=m w) :
    q.1=w.1 ∧ nativeDiskCover n R q.2=nativeDiskCover n R w.2 := by
  have e := (post q).2.trans ((congrArg (collarBase x d n G) eq).trans (post w).2.symm)
  have ee := C.chart.injOn (post q).1 (post w).1 e
  change normalUniformizingCoordinates n (axisBoxJoin (q.1.val,q.2.val))=normalUniformizingCoordinates n (axisBoxJoin (w.1.val,w.2.val)) at ee
  rw [join_cov,join_cov] at ee
  have hev := congrArg boxSplit ee
  rw [boxSplit_join,boxSplit_join] at hev
  exact ⟨Subtype.ext (congrArg Prod.fst hev),Subtype.ext (congrArg Prod.snd hev)⟩
include hn in
theorem postedWholeBox_embedding_iff (a : axisPlane) (R : ℝ)
    (m : C(Metric.ball a R × puncturedNativeDisk R,EitherFilled x d n)) (post : punctAxisPosting x d G C n m) :
    Topology.IsOpenEmbedding m ↔ ∀ (b : Metric.ball a R) (q w : puncturedNativeDisk R),
      nativeDiskCover n R q=nativeDiskCover n R w → m (b,q)=m (b,w) → q=w := by
  refine ⟨fun h b q w _ eq=>congrArg Prod.snd (h.injective eq),?_⟩
  intro h
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap m.continuous _ (postedWholeBox_open x d G C n hn a R m post)
  rintro ⟨b,q⟩ ⟨c,w⟩ eq
  obtain ⟨e,k⟩ := posted_equal_same_fibre x d G C n a R m post eq
  change b=c at e; subst c
  exact Prod.ext rfl (h b q w k eq)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.postedWholeBox_open
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.postedWholeBox_embedding_iff
