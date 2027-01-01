import KnotHolonomy.ContractRevision20261109.SourceActualCapSlitSheets
import KnotHolonomy.ContractRevision20261109.SourceCapBranchedTopology

/-! The actual common Euclidean ball inside every original SOURCE slit,
and its literal copies in the same filled cyclic cap. This supplies the
same-space coordinate region for finite relative membrane perturbations.
It does not supply their intersection pairing or Poincare duality. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Metric
namespace KnotHolonomy.ContractRevision20261109.SourceCapOriginBall
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapRadialCurtain
open SourceActualCapSlitContraction SourceActualCapSlitSheets SourceActualCapCyclicCover
open SourceCapBranchedCarrier SourceCapBranchedTopology

abbrev OriginBall := Metric.ball (0:E4) (1/2:ℝ)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem originBall_subset_slit : (OriginBall : Set E4) ⊆ sourceCurtainComplementSet x d := by
  intro q hq
  have hnorm : ‖q‖<1/2 := mem_ball_zero_iff.mp hq
  refine ⟨mem_closedBall_zero_iff.mpr (by linarith),?_⟩
  intro hc
  exact (not_lt_of_ge hnorm.le) (sourceRadialCurtain_norm x d q hc).1

def originBallToSlit : C(OriginBall,SourceCapSlit x d) where
  toFun q := ⟨q.val,originBall_subset_slit x d q.property⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

theorem originBallToSlit_value (q : OriginBall) : (originBallToSlit x d q).val=q.val := rfl

theorem originBallToSlit_range : range (originBallToSlit x d)=
    {q : SourceCapSlit x d | ‖q.val‖<1/2} := by
  ext q
  constructor
  · rintro ⟨w,rfl⟩
    exact mem_ball_zero_iff.mp w.property
  · intro hq
    exact ⟨⟨q.val,mem_ball_zero_iff.mpr hq⟩,Subtype.ext rfl⟩

theorem originBallToSlit_isOpenEmbedding : IsOpenEmbedding (originBallToSlit x d) := by
  refine ⟨?_,?_⟩
  · apply IsEmbedding.of_comp (originBallToSlit x d).continuous continuous_subtype_val
    exact (IsEmbedding.subtypeVal : IsEmbedding (fun q : OriginBall => q.val))
  · rw [originBallToSlit_range]
    exact isOpen_lt continuous_subtype_val.norm continuous_const

def originBallSheet (n : ℕ) (e : CapSlitCoverFiber x d n) :
    C(OriginBall,CapFilledCarrier x d n) :=
  (⟨capCoverInclusion x d n,capCoverInclusion_continuous x d n⟩ :
    C(CapCyclicComplementCover x d n,CapFilledCarrier x d n)).comp
      ((capSlitSheet x d n e).comp (originBallToSlit x d))

theorem originBallSheet_projection (n : ℕ) (e : CapSlitCoverFiber x d n) (q : OriginBall) :
    (capBranchedProjection x d n (originBallSheet x d n e q)).val=q.val := by
  change ((capCyclicCoverProjection x d n (capSlitSheet x d n e
    (originBallToSlit x d q))).val:E4)=q.val
  have h:=congrFun (capSlitSheet_projection x d n e) (originBallToSlit x d q)
  exact congrArg (fun y : SourceCapComplement x d => (y.val:E4)) h

theorem originBallSheet_isOpenEmbedding (n : ℕ) (e : CapSlitCoverFiber x d n) :
    IsOpenEmbedding (originBallSheet x d n e) :=
  (capCoverInclusion_isOpenEmbedding x d n).comp
    ((capSlitSheet_isOpenEmbedding x d n e).comp (originBallToSlit_isOpenEmbedding x d))

theorem originBallSheet_zero (n : ℕ) (e : CapSlitCoverFiber x d n) :
    originBallSheet x d n e ⟨0,mem_ball_self (by norm_num)⟩=capCoverInclusion x d n e.val := by
  change capCoverInclusion x d n (capSlitSheet x d n e (sourceCapSlitOrigin x d))=_
  rw [capSlitSheet_base]

theorem originBallSheet_pairwise_disjoint (n : ℕ) :
    Pairwise (fun e f : CapSlitCoverFiber x d n =>
      Disjoint (range (originBallSheet x d n e)) (range (originBallSheet x d n f))) := by
  intro e f hef
  apply Set.disjoint_left.mpr
  rintro q ⟨a,rfl⟩ ⟨b,heq⟩
  have h : capSlitSheet x d n f (originBallToSlit x d b)=
      capSlitSheet x d n e (originBallToSlit x d a) :=
    capCoverInclusion_injective x d n heq
  exact Set.disjoint_left.mp (capSlitSheet_pairwise_disjoint x d n hef)
    (mem_range_self _) ⟨originBallToSlit x d b,h⟩

#print axioms originBall_subset_slit
#print axioms originBallSheet_projection
#print axioms originBallSheet_isOpenEmbedding
#print axioms originBallSheet_pairwise_disjoint
end KnotHolonomy.ContractRevision20261109.SourceCapOriginBall
