import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25AllPointTrueCollarEquivalence
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover SourceCapBranchedCarrier
open SourceCapBranchedTopology SourceActualCapInteriorCollar
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Family.KnotComplement GG01 GG22
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
open Filter SourceActualCapNormalCharts
open scoped _root_.Topology
theorem fullCollar_forward_axis_continuous (hn : 0<n) (v : boundaryCylinder x d n) (h : v.1.val.2∈range d.representative) :
    ContinuousAt (originalFullCollarForward x d n) v := by
  let F := originalFullCollarForward x d n
  let q (b : boundaryCylinder x d n) := (b.1.val.2,b.2)
  have cq : Continuous q := ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  let f (b : boundaryCylinder x d n) := (F b).val.2
  have e (b) : capBranchedProjection x d n (f b)=capOrdinaryBall x d (q b) := Subtype.ext (F b).property
  have hd : (capBranchedProjection x d n (f v)).val∈sourceCapDivisor x d := by rw [e]; exact (collarKnot_divisor x d (q v)).mpr h
  obtain ⟨s,hs⟩ := (capBranchedProjection_divisor_iff x d n (f v)).mp hd
  have tf : ContinuousAt f v := by
    change Tendsto f (𝓝 v) (𝓝 (f v)); rw [←hs]
    apply actual_filled_axis_from_projection x d n hn s f
    have eq : capOrdinaryBall x d (q v)=capAxisPointInBall x d s := (e v).symm.trans (congrArg (capBranchedProjection x d n) hs.symm)
    rw [←eq,show (fun b=>capBranchedProjection x d n (f b))=capOrdinaryBall x d ∘ q from funext e]; exact ((capOrdinaryBall_cont x d).comp cq).continuousAt
  exact tendsto_subtype_rng.mpr (cq.continuousAt.prodMk tf)
theorem fullCollar_backward_axis_continuous (hn : 0<n) (v : ActualOutgoingFilledSeam x d n) (h : v.val.1.1∈range d.representative) :
    ContinuousAt (originalFullCollarBackward x d n) v := by
  let F := originalFullCollarBackward x d n
  let q (b : ActualOutgoingFilledSeam x d n) := b.val.1.1
  have cq : Continuous q := continuous_fst.comp (continuous_fst.comp continuous_subtype_val)
  let f (b : ActualOutgoingFilledSeam x d n) := (F b).1.val.1
  have e (b) : capBranchedProjection x d n (f b)=sphereBall (q b) := Subtype.ext (F b).1.property
  have hd : (capBranchedProjection x d n (f v)).val∈sourceCapDivisor x d := by rw [e]; exact (sphereKnot_divisor x d (q v)).mpr h
  obtain ⟨s,hs⟩ := (capBranchedProjection_divisor_iff x d n (f v)).mp hd
  have tf : ContinuousAt f v := by
    change Tendsto f (𝓝 v) (𝓝 (f v)); rw [←hs]
    apply actual_filled_axis_from_projection x d n hn s f
    have eq : sphereBall (q v)=capAxisPointInBall x d s := (e v).symm.trans (congrArg (capBranchedProjection x d n) hs.symm)
    have cs : Continuous sphereBall := continuous_subtype_val.subtype_mk _
    rw [←eq,show (fun b=>capBranchedProjection x d n (f b))=sphereBall ∘ q from funext e]; exact (cs.comp cq).continuousAt
  have cf : ContinuousAt (fun b=> (F b).1) v := tendsto_subtype_rng.mpr (tf.prodMk cq.continuousAt)
  exact cf.prodMk ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).continuousAt)
#print axioms fullCollar_forward_axis_continuous
#print axioms fullCollar_backward_axis_continuous
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
