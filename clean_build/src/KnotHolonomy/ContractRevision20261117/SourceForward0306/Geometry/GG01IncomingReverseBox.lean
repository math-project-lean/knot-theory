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
open KnotHolonomy.Family.KnotNormalTwoFrame (normalDirections)
abbrev unknotPlane := LinearMap.ker unknotNormalReadout.toLinearMap
def unkJoin (p : unknotPlane × E2) : E4 := p.1.val + normalDirections unknotRepresentative 1 p.2
theorem unkJoin_normal (p : unknotPlane × E2) : unknotNormalReadout (unkJoin p)=p.2 := by
  have h : unknotNormalReadout p.1.val=0 := p.1.property
  change unknotNormalReadout (p.1.val+normalDirections unknotRepresentative 1 p.2)=p.2
  rw [map_add,h,unknotNormalReadout_normal,zero_add]
def incomingCapAmbient (p : UnitS3 × capAttachmentTimeOpen x d) := (incomingAttachmentCapPoint x d p).val
theorem incomingCap_embedding : Topology.IsOpenEmbedding (incomingCapAmbient x d) :=
  SourceActualIncomingUnknotCollar001.incomingCapBall.isOpen.isOpenEmbedding_subtypeVal.comp (incomingAttachmentCapPoint_isOpenEmbedding x d)
def unkPos {a : unknotPlane} {r : ℝ} (q : Metric.ball a r × fullDisk r) := unkJoin (q.1.val,q.2.val)
theorem actualIncomingReverseBase (a : unknotPlane) (p : UnitS3 × capAttachmentTimeOpen x d)
    (cp : incomingCapAmbient x d p=a.val) (op : originalCollarAmbient x d G false p∈C.chart.target) :
    ∃ r : ℝ, 0<r ∧ ∃ k : C(Metric.ball a r × fullDisk r, UnitS3 × capAttachmentTimeOpen x d),
      ∃ Y : C(Metric.ball a r × fullDisk r,Model 4), ∀ q,
        incomingCapAmbient x d (k q)=unkPos q ∧ Y q∈C.chart.source ∧
        C.chart (Y q)=originalCollarAmbient x d G false (k q) ∧
        (normalProjection (Y q)=0 ↔ q.2.val=0) ∧ ‖normalProjection (Y q)‖<1 := by
  letI : Nonempty (UnitS3 × capAttachmentTimeOpen x d) := ⟨p⟩
  let E := (incomingCap_embedding x d).toOpenPartialHomeomorph (incomingCapAmbient x d)
  let c : unknotPlane × E2 := (a,0)
  have jc : unkJoin c=a.val := by simp [c,unkJoin]
  have ee : E p=unkJoin c := cp.trans jc.symm
  have ps : p∈E.source := by rw [show E.source=univ from Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source ..]; trivial
  have tc : unkJoin c∈E.target := ee ▸ E.map_source ps
  let K (q : unknotPlane × E2) := E.symm (unkJoin q)
  let O (q : unknotPlane × E2) := originalCollarAmbient x d G false (K q)
  let Y (q : unknotPlane × E2) := C.chart.symm (O q)
  have cj : Continuous unkJoin := (continuous_subtype_val.comp continuous_fst).add ((normalDirections unknotRepresentative 1).continuous.comp continuous_snd)
  have ck (q) (h : unkJoin q∈E.target) : ContinuousAt K q :=
    (E.symm.continuousOn.continuousAt (E.open_target.mem_nhds h)).comp cj.continuousAt
  have co (q) (h : unkJoin q∈E.target) : ContinuousAt O q :=
    (originalCollar_embedding x d G false).continuous.continuousAt.comp (ck q h)
  have cy (q) (h : unkJoin q∈E.target) (t : O q∈C.chart.target) : ContinuousAt Y q :=
    (C.chart.symm.continuousOn.continuousAt (C.chart.open_target.mem_nhds t)).comp (co q h)
  have kp : K c=p := by change E.symm (unkJoin c)=p; rw [←ee,E.left_inv ps]
  have ot : O c∈C.chart.target := by change originalCollarAmbient x d G false (K c)∈_; rwa [kp]
  have isAxis (q) (h : unkJoin q∈E.target) (t : O q∈C.chart.target) : normalProjection (Y q)=0 ↔ q.2=0 := by
    rw [normalProjection_eq_zero_iff,←C.surface_iff _ (C.chart.map_target t)]
    change C.chart (C.chart.symm (O q))∈_ ↔ _
    rw [C.chart.right_inv t]
    change (incomingAttachmentOriginalPoint x d G (K q)).val∈_ ↔ _
    rw [←actualIncomingAttachment_divisor_iff]
    change _ ∧ _ ↔ _
    rw [←unknotNormalReadout_eq_zero_iff]
    change unknotNormalReadout (E (K q))=0 ↔ _
    rw [show E (K q)=unkJoin q from E.right_inv h,unkJoin_normal]
  have hh : ‖normalProjection (Y c)‖<1 := by rw [(isAxis c tc ot).mpr rfl,norm_zero]; norm_num
  have good : ∀ᶠ q in 𝓝 c, unkJoin q∈E.target ∧ O q∈C.chart.target ∧ ‖normalProjection (Y q)‖<1 := by
    filter_upwards [cj.continuousAt.preimage_mem_nhds (E.open_target.mem_nhds tc),(co c tc).preimage_mem_nhds (C.chart.open_target.mem_nhds ot),
      ((normalProjection.continuous.continuousAt.comp (cy c tc ot)).norm).eventually (Iio_mem_nhds hh)] with q h t b using ⟨h,t,b⟩
  obtain ⟨r,hr,box⟩ := Metric.mem_nhds_iff.mp good
  let J (q : Metric.ball a r × fullDisk r) : unknotPlane × E2 := (q.1.val,q.2.val)
  have cJ : Continuous J := by dsimp [J]; fun_prop
  have hq (q : Metric.ball a r × fullDisk r) := box (a:=J q) (by change dist (J q) c<r; rw [Prod.dist_eq,max_lt_iff]; exact ⟨q.1.property,by simpa [J,c] using q.2.property⟩)
  refine ⟨r,hr,⟨K ∘ J,continuous_iff_continuousAt.mpr (fun q=>(ck _ (hq q).1).comp cJ.continuousAt)⟩,
    ⟨Y ∘ J,continuous_iff_continuousAt.mpr (fun q=>(cy _ (hq q).1 (hq q).2.1).comp cJ.continuousAt)⟩,?_⟩
  intro q
  exact ⟨E.right_inv (hq q).1,C.chart.map_target (hq q).2.1,C.chart.right_inv (hq q).2.1,isAxis _ (hq q).1 (hq q).2.1,(hq q).2.2⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualIncomingReverseBase
