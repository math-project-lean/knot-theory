import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01IncomingReverseLift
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
open KnotHolonomy.Family.KnotNormalTwoFrame (normalDirections)
def unkTang (z : E4) : unknotPlane :=
  ⟨z-normalDirections unknotRepresentative 1 (unknotNormalReadout z),by
    change unknotNormalReadout (_-_) = 0; rw [map_sub,unknotNormalReadout_normal,sub_self]⟩
theorem unkTang_cont : Continuous unkTang :=
  (continuous_id.sub ((normalDirections unknotRepresentative 1).continuous.comp unknotNormalReadout.continuous)).subtype_mk _
def incomingSplit (s : IncomingNativeFilledSeam x d n) : unknotPlane × E2 :=
  (unkTang (incomingCapAmbient x d s.val.1),s.val.2)
theorem incomingSplit_cont : Continuous (incomingSplit x d n) :=
  ((unkTang_cont.comp (incomingCap_embedding x d).continuous).comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)
theorem incomingSplit_proj (s : IncomingNativeFilledSeam x d n) :
    unkJoin ((incomingSplit x d n s).1,coverMap n (incomingSplit x d n s).2)=incomingCapAmbient x d s.val.1 := by
  change _ - normalDirections _ _ (unknotNormalReadout _) + normalDirections _ _ (coverMap n s.val.2)=_
  rw [s.property]; exact sub_add_cancel _ _
theorem incomingRestrict (a : axisPlane) (R : ℝ) (hR : 0<R)
    (L : C(axisBox a R,IncomingNativeFilledSeam x d n)) (c : unknotPlane)
    (e : incomingSplit x d n (L (boxCenter a hR))=(c,0)) (t : ℝ) (ht : 0<t) :
    ∃ r : ℝ, ∃ hr : 0<r, ∃ le : r≤R,
      ∃ η : C(axisBox a r, Metric.ball c t × fullDisk t),
        ∀ q,(η q).1.val=(incomingSplit x d n (L (boxIncl le q))).1 ∧
          (η q).2.val=(incomingSplit x d n (L (boxIncl le q))).2 := by
  let X := (incomingSplit x d n) ∘ L
  have cx : Continuous X := (incomingSplit_cont x d n).comp L.continuous
  let U := Metric.ball c t ×ˢ Metric.ball (0:E2) t
  have ou : IsOpen U := Metric.isOpen_ball.prod Metric.isOpen_ball
  have he : X (boxCenter a hR)∈U := by change incomingSplit x d n _∈_; rw [e]; exact ⟨Metric.mem_ball_self ht,Metric.mem_ball_self ht⟩
  have hh := (ou.preimage cx).mem_nhds he
  obtain ⟨j,hj,sub⟩ := Metric.mem_nhds_iff.mp hh
  let r := min R j
  let le : r≤R := min_le_left _ _
  have inc (q : axisBox a r) : X (boxIncl le q)∈U := by
    apply sub
    change dist _ _ < j; rw [Prod.dist_eq,max_lt_iff]
    exact ⟨lt_of_lt_of_le q.1.property (min_le_right _ _),by change dist q.2.val 0<j; rw [dist_zero_right]; exact lt_of_lt_of_le q.2.property (min_le_right _ _)⟩
  have cc := cx.comp (boxIncl_cont (a:=a) le)
  let η (q : axisBox a r) : Metric.ball c t × fullDisk t :=
    (⟨(X (boxIncl le q)).1,(inc q).1⟩,⟨(X (boxIncl le q)).2,by simpa only [Metric.mem_ball,dist_zero_right] using (inc q).2⟩)
  have cη : Continuous η := ((continuous_fst.comp cc).subtype_mk _).prodMk ((continuous_snd.comp cc).subtype_mk _)
  exact ⟨r,lt_min hR hj,le,⟨η,cη⟩,fun q=>⟨rfl,rfl⟩⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingRestrict
