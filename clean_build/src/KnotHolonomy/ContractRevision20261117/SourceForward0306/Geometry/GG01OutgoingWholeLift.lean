import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01ActualCyclicDisk
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01IncomingWholeLift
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
def incDiskBox {a : axisPlane} {R : ℝ} (q : Metric.ball a R × puncturedNativeDisk R) :
    Metric.ball a R × fullDisk R := (q.1,capDiskIncl q.2)
def origPunctPos {a : axisPlane} {R : ℝ} (q : Metric.ball a R × puncturedNativeDisk R) :=
  originalBoxPos (incDiskBox q)
theorem outgoingBoxProjection {a : axisPlane} {R : ℝ}
    (k : C(Metric.ball a R × fullDisk R,UnitS3 × capAttachmentTimeOpen x d))
    (hk : ∀ q,originalCollarAmbient x d G true (k q)∈range (Completion.surfaceMap d.disk) ↔ q.2.val=0) :
    ∃ H : C(Metric.ball a R × puncturedNativeDisk R,SourceCapComplement x d),
      ∀ q,(H q).val.val=(capAttachmentCapPoint x d (k (incDiskBox q))).val := by
  let i := incDiskBox (a:=a) (R:=R)
  have ci : Continuous i := by exact continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  let P (q : Metric.ball a R × puncturedNativeDisk R) := capAttachmentCapPoint x d (k (i q))
  have cP : Continuous P := (capAttachmentCapPoint_isOpenEmbedding x d).continuous.comp (k.continuous.comp ci)
  let B (q : Metric.ball a R × puncturedNativeDisk R) : ClosedBall4 := ⟨(P q).val,by
    have hh : (P q).val∈Metric.ball 0 1 := (P q).property
    exact Metric.ball_subset_closedBall hh⟩
  have cb : Continuous B := (continuous_subtype_val.comp cP).subtype_mk _
  let h (q : Metric.ball a R × puncturedNativeDisk R) : SourceCapComplement x d := ⟨B q,by
    intro hz; apply q.2.property.1; apply (hk (i q)).mp
    exact (actualCapAttachment_divisor_iff x d G (k (i q))).mp hz⟩
  exact ⟨⟨h,cb.subtype_mk _⟩,fun _=>rfl⟩
theorem outgoingOriginalWholeLift (a : axisPlane) (ha : a.val∈C.chart.source)
    (hp : C.chart a.val∈range (originalCollarAmbient x d G true)) :
    ∃ R : ℝ, ∃ hR : 0<R,
    ∃ k : C(Metric.ball a R × fullDisk R, UnitS3 × capAttachmentTimeOpen x d),
    ∀ v : puncturedNativeDisk R, ∃ s : CapCyclicComplementCover x d n,
      ∃! L : C(Metric.ball a R × puncturedNativeDisk R,CapCyclicComplementCover x d n),
        L (⟨a,Metric.mem_ball_self hR⟩,v)=s ∧ ∀ q,
          (capProj x d n (L q)).val.val=(capAttachmentCapPoint x d (k (boxPower n (incDiskBox q)))).val ∧
          originalCollarAmbient x d G true (k (boxPower n (incDiskBox q)))=uniformizingMap G n C (origPunctPos q) := by
  obtain ⟨R,hR,k,hk⟩ := actualOriginalSeamBox x d G C true a ha hp
  obtain ⟨H,hH⟩ := outgoingBoxProjection x d G k (fun q=>(hk q).2.2)
  refine ⟨R,hR,k,?_⟩
  intro v
  let A : Metric.ball a R := ⟨a,Metric.mem_ball_self hR⟩
  obtain ⟨s,es⟩ := capCyclicCoverProjection_surjective x d n (H (A,nativeDiskCover n R v))
  obtain ⟨L,el,pl⟩ := actualCapParametricDisk x d a R hR n R H v s es
  have e (q) : (capProj x d n (L q)).val.val=(capAttachmentCapPoint x d (k (boxPower n (incDiskBox q)))).val := by
    rw [pl]; exact hH _
  refine ⟨s,L,⟨el,?_⟩,?_⟩
  · intro q
    refine ⟨e q,?_⟩
    change _=C.chart (normalUniformizingCoordinates n (axisBoxJoin (q.1.val,q.2.val)))
    rw [join_cov]; exact (hk _).2.1
  · intro T hT
    letI : PreconnectedSpace (Metric.ball a R) := isPreconnected_iff_preconnectedSpace.mp (convex_ball a R).isPreconnected
    letI := nativeDisk_pathConnected v
    apply ContinuousMap.coe_injective
    exact (capCyclicCoverProjection_isCovering x d n).eq_of_comp_eq T.continuous L.continuous
      (funext (fun q=>Subtype.ext (Subtype.ext ((hT.2 q).1.trans (e q).symm)))) (A,v) (hT.1.trans el.symm)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.outgoingOriginalWholeLift
