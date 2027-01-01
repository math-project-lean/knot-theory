import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01ActualSeamTraceHomotopy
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
theorem incomingJointWindow (a : axisPlane) (ha : a.val∈C.chart.source)
    (hp : C.chart a.val∈range (originalCollarAmbient x d G false)) :
    ∃ r : ℝ,0<r ∧ ∃ k : C(axisBox a r,UnitS3 × capAttachmentTimeOpen x d),
    ∃ f : C(punctBox (a:=a) (R:=r),IncomingNativeFilledSeam x d n),
      (∀ q,originalCollarAmbient x d G false (k q)=C.chart (originalBoxPos q) ∧
        (originalCollarAmbient x d G false (k q)∈range (Completion.surfaceMap d.disk) ↔ q.2.val=0)) ∧
      (∀ q,(f q).val.2≠0 ∧ origPunctPos q∈OffAxisSource n C ∧
        originalCollarAmbient x d G false (f q).val.1=uniformizingMap G n C (origPunctPos q)) ∧
      Topology.IsOpenEmbedding f := by
  obtain ⟨R,hR,k,hk⟩ := actualOriginalSeamBox x d G C false a ha hp
  obtain ⟨T,hT,U,_,E,hE,_⟩ := actualIncomingInverseOnOpenCap x d G C n hn a ha hp
  let r := min R T
  have lr : r≤R := min_le_left _ _
  have lt : r≤T := min_le_right _ _
  let K : C(axisBox a r,UnitS3 × capAttachmentTimeOpen x d) := k.comp ⟨boxIncl lr,boxIncl_cont lr⟩
  let i (q : punctBox (a:=a) (R:=r)) : punctBox (a:=a) (R:=T) :=
    (⟨q.1.val,Metric.ball_subset_ball lt q.1.property⟩,⟨q.2.val,q.2.property.1,q.2.property.2.trans_le lt⟩)
  have ci : Continuous i := ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  let f : C(punctBox (a:=a) (R:=r),IncomingNativeFilledSeam x d n) := ⟨fun q=>(E (i q)).val,continuous_subtype_val.comp (E.continuous.comp ci)⟩
  let m : C(punctBox (a:=a) (R:=r),EitherFilled x d n) := ⟨Sum.inr ∘ f,continuous_inr.comp f.continuous⟩
  have post : punctAxisPosting x d G C n m := by
    intro q
    have H := hE (i q)
    rw [GG13.actualOffAxisSource_eq] at H
    exact ⟨H.2.1.1,H.2.2.symm⟩
  have inj : Injective m := by
    intro u v eq
    have e : i u=i v := E.injective (Subtype.ext (Sum.inr.inj eq))
    exact Prod.ext (Subtype.ext (congrArg (fun z=>z.1.val) e)) (Subtype.ext (congrArg (fun z=>z.2.val) e))
  have em : Topology.IsOpenEmbedding m := .of_continuous_injective_isOpenMap m.continuous inj (postedWholeBox_open x d G C n hn a r m post)
  exact ⟨r,lt_min hR hT,K,f,fun q=>(hk (boxIncl lr q)).2,fun q=>hE (i q),
    Topology.IsOpenEmbedding.of_comp f Topology.IsOpenEmbedding.inr em⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingJointWindow
