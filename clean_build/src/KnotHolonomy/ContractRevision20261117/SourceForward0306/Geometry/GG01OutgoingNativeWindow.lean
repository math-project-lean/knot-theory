import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01IncomingActualInverse
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualModelTubeCoordinates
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
open SourceActualCapNormalCharts SourceActualCapLocalNativeTube SourceCapNativeTubeDiffeomorph
open SourceCapHalfspaceModel SourceActualCapContractibleCharts SourceActualCapLocalBaseRetraction
def capOrdinaryBall (p : UnitS3 × capAttachmentTimeOpen x d) : ClosedBall4 :=
  ⟨(capAttachmentCapPoint x d p).val, Metric.ball_subset_closedBall (show (capAttachmentCapPoint x d p).val∈Metric.ball 0 1 from (capAttachmentCapPoint x d p).property)⟩
theorem capOrdinaryBall_cont : Continuous (capOrdinaryBall x d) :=
  (continuous_subtype_val.comp (capAttachmentCapPoint_isOpenEmbedding x d).continuous).subtype_mk _
theorem outgoingActualNativeWindow (a : axisPlane) (ha : a.val∈C.chart.source)
    (hp : C.chart a.val∈range (originalCollarAmbient x d G true)) :
    ∃ R : ℝ, ∃ hR : 0<R, ∃ p : CapSurface x,
    ∃ k : C(axisBox a R,UnitS3 × capAttachmentTimeOpen x d),
    ∃ Y : C(axisBox a R,CapSmoothFullDomain x d p), ∀ q,
      originalBoxPos q∈C.chart.source ∧ originalCollarAmbient x d G true (k q)=C.chart (originalBoxPos q) ∧
      capLocalNativeTube x d p (Y q)=capOrdinaryBall x d (k q) ∧
      ((Y q).2.val=0 ↔ q.2.val=0) := by
  obtain ⟨R,hR,k,hk⟩ := actualOriginalSeamBox x d G C true a ha hp
  let q0 := boxCenter a hR
  let P (q : axisBox a R) := capOrdinaryBall x d (k q)
  have cP : Continuous P := (capOrdinaryBall_cont x d).comp k.continuous
  have div : (P q0).val∈sourceCapDivisor x d :=
    (actualCapAttachment_divisor_iff x d G _).mpr ((hk q0).2.2.mpr rfl)
  obtain ⟨p,eq⟩ := div
  let u := capContractibleChartPoint x d p
  let zero : CapSmoothFullDomain x d p := (u,⟨0,Metric.mem_ball_self (capLocalNativeRadius_pos x d)⟩)
  have h0 : capLocalNativeTube x d p zero=P q0 := Subtype.ext ((capLocalNativeTube_axis x d p u).trans eq)
  let W := capSmoothLocalTubeImage x d p
  have hw : P q0∈W := ⟨zero,h0⟩
  have nh := (W.isOpen.preimage cP).mem_nhds hw
  obtain ⟨j,hj,sub⟩ := Metric.mem_nhds_iff.mp nh
  let r := min R j
  let le : r≤R := min_le_left _ _
  have inc (q : axisBox a r) : P (boxIncl le q)∈W := by
    apply sub; change dist _ _ < j; rw [Prod.dist_eq,max_lt_iff]
    exact ⟨lt_of_lt_of_le q.1.property (min_le_right _ _),by change dist q.2.val 0<j; rw [dist_zero_right]; exact lt_of_lt_of_le q.2.property (min_le_right _ _)⟩
  let Q (q : axisBox a r) : W := ⟨P (boxIncl le q),inc q⟩
  let D := capLocalNativeTubeDiffeomorph x d p
  let Y (q : axisBox a r) := D.symm (Q q)
  have cY : Continuous Y := D.symm.toHomeomorph.continuous.comp ((cP.comp (boxIncl_cont le)).subtype_mk _)
  have ey (q) : capLocalNativeTube x d p (Y q)=P (boxIncl le q) :=
    congrArg Subtype.val (D.apply_symm_apply (Q q))
  refine ⟨r,lt_min hR hj,p,⟨k ∘ boxIncl le,k.continuous.comp (boxIncl_cont le)⟩,⟨Y,cY⟩,?_⟩
  intro q
  refine ⟨(hk (boxIncl le q)).1,(hk (boxIncl le q)).2.1,ey q,?_⟩
  change (Y q).2.val=0 ↔ _
  rw [←capLocalNativeTube_divisor_iff x d p,ey]
  exact (actualCapAttachment_divisor_iff x d G _).trans (hk (boxIncl le q)).2.2
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.outgoingActualNativeWindow
