import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01IncomingWholeUnique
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
include hn in
theorem incomingSeed_over (p : UnitS3 × capAttachmentTimeOpen x d) :
    ∃ s : IncomingNativeFilledSeam x d n,s.val.1=p := by
  let b := unknotNormalReadout (incomingAttachmentCapPoint x d p).val
  obtain ⟨w,hw⟩ := positiveNativeUniformizing_onto n hn (normalInclusion b)
  have eq := congrArg normalProjection hw
  rw [normalProjection_normalUniformizingCoordinates,original_normalProjection_inclusion] at eq
  exact ⟨⟨(p,normalProjection w),eq⟩,rfl⟩
include hn in
theorem incomingOriginalUniqueSheet (a : axisPlane) (ha : a.val∈C.chart.source)
    (hp : C.chart a.val∈range (originalCollarAmbient x d G false)) :
    ∃ R : ℝ, ∃ hR : 0<R, ∃ v : puncturedNativeDisk R, ∃ s : IncomingNativeFilledSeam x d n,
    ∃! L : C(Metric.ball a R × fullDisk R,IncomingNativeFilledSeam x d n),
      L (⟨a,Metric.mem_ball_self hR⟩,capDiskIncl v)=s ∧ ∀ q,
        originalBoxPos q ∈ uniformizingSource G n C ∧
        originalCollarAmbient x d G false (L q).val.1=uniformizingMap G n C (originalBoxPos q) ∧
        ((L q).val.2=0 ↔ q.2.val=0) := by
  obtain ⟨R,hR,H⟩ := actualIncomingWholeLift x d G C n hn a ha hp
  obtain ⟨T,hT,k,hk⟩ := actualOriginalSeamBox x d G C false a ha hp
  let r := min R T / 2
  have hr : 0<r := half_pos (lt_min hR hT)
  have rR := lt_of_lt_of_le (half_lt_self (lt_min hR hT)) (min_le_left R T)
  have rT := lt_of_lt_of_le (half_lt_self (lt_min hR hT)) (min_le_right R T)
  let z := polarPoint (r,0)
  have hz : ‖z‖=r := by rw [show z=polarPoint (r,0) from rfl,polarPoint_norm,abs_of_pos hr]
  let v : puncturedNativeDisk R := ⟨z,norm_pos_iff.mp (hz ▸ hr),hz ▸ rR⟩
  let q : Metric.ball a T × fullDisk T := (⟨a,Metric.mem_ball_self hT⟩,⟨coverMap n z,by rw [coverMap_norm,hz]; exact rT⟩)
  obtain ⟨s,es⟩ := incomingSeed_over x d n hn (k q)
  have eb := (hk q).2.1
  have eq : originalCollarAmbient x d G false s.val.1=uniformizingMap G n C
        (originalBoxPos (⟨a,Metric.mem_ball_self hR⟩,capDiskIncl v)) := by
    rw [es,eb]; change C.chart (axisBoxJoin (a,coverMap n z))=C.chart (normalUniformizingCoordinates n (axisBoxJoin (a,z)))
    rw [join_cov]
  obtain ⟨L,eL,hL⟩ := H v s eq
  refine ⟨R,hR,v,s,L,⟨eL,hL⟩,?_⟩
  intro T hT
  exact incomingBox_seedDetermines x d G n hn a R T L (fun q=>(hT.2 q).2.1.trans (hL q).2.1.symm)
    (fun q=>(hT.2 q).2.2) (⟨a,Metric.mem_ball_self hR⟩,v) (hT.1.trans eL.symm)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingOriginalUniqueSheet
