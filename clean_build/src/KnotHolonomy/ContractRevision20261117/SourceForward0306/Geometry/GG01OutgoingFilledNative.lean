import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01OutgoingNativeWindow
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
open SourceCapHalfspaceModel SourceActualCapContractibleCharts
include hn in
theorem actualOutgoingFilledNative (a : axisPlane) (ha : a.val∈C.chart.source)
    (hp : C.chart a.val∈range (originalCollarAmbient x d G true)) :
    ∃ R : ℝ, ∃ hr : 0<R, ∃ p : CapSurface x,
    ∃ k : C(axisBox a R,UnitS3 × capAttachmentTimeOpen x d),
    ∃ L : C(axisBox a R,CapFullChartDomain x d p), ∀ q,
      originalBoxPos q∈uniformizingSource G n C ∧ originalCollarAmbient x d G true (k (boxPower n q))=uniformizingMap G n C (originalBoxPos q) ∧
      capBranchedProjection x d n (capFullChartMap x d n p (L q))=capOrdinaryBall x d (k (boxPower n q)) ∧
      ((L q).2.val=0 ↔ q.2.val=0) := by
  obtain ⟨R,hr,p,k,Y,hY⟩ := outgoingActualNativeWindow x d G C a ha hp
  let T := capLocalNativeRadius x d
  let h : C(axisBox a R,E2) := ⟨fun q=>(Y q).2.val,continuous_subtype_val.comp (continuous_snd.comp Y.continuous)⟩
  have pair (q) : h q=0 ↔ q.2.val=0 := (hY q).2.2.2
  have bound (q) : ‖h q‖<T := by
    have hh : (Y q).2.val∈Metric.ball 0 T := (Y q).2.property
    change ‖(Y q).2.val‖<T
    simpa only [Metric.mem_ball,dist_zero_right] using hh
  let z := polarPoint (R/2,0)
  have hz : ‖z‖=R/2 := by rw [show z=polarPoint (R/2,0) from rfl,polarPoint_norm,abs_of_pos (half_pos hr)]
  let v : puncturedNativeDisk R := ⟨z,norm_pos_iff.mp (hz ▸ half_pos hr),hz ▸ half_lt_self hr⟩
  let c : axisBox a R := (⟨a,Metric.mem_ball_self hr⟩,capDiskIncl v)
  let b := h (boxPower n c)
  obtain ⟨s,hs⟩ := positiveNativeUniformizing_onto n hn (normalInclusion b)
  have ew := congrArg normalProjection hs; rw [normalProjection_normalUniformizingCoordinates,original_normalProjection_inclusion] at ew
  have h0 : normalProjection s≠0 := by
    intro ez; have hb : b=0 := by rw [←ew,ez]; simp [coverMap]
    exact v.property.1 ((actualNormalCover_eq_zero_iff n _).mp ((pair _).mp hb))
  let w : puncturedNativeDisk T := ⟨normalProjection s,h0,by rw [←coverMap_norm n (normalProjection s),ew]; exact bound _⟩
  obtain ⟨F,init,lift⟩ := exists_filledNativeBoxLift a R hr n hn R T h pair bound v w ew
  have bd (q) : F q ∈ Metric.ball 0 T := by
    rw [Metric.mem_ball,dist_zero_right,←coverMap_norm n (F q),(lift q).1]; exact bound _
  let L (q : axisBox a R) : CapFullChartDomain x d p := ((Y (boxPower n q)).1,⟨F q,bd q⟩)
  have cL : Continuous L := (continuous_fst.comp (Y.continuous.comp (boxPower_continuous n))).prodMk (F.continuous.subtype_mk _)
  refine ⟨R,hr,p,k,⟨L,cL⟩,?_⟩
  intro q
  have e : normalUniformizingCoordinates n (originalBoxPos q)=originalBoxPos (boxPower n q) := join_cov (q.1.val,q.2.val)
  have e2 : capFullLocalProductCover x d n p (L q)=Y (boxPower n q) := Prod.ext rfl (Subtype.ext (lift q).1)
  have eq := capBranchedProjection_chart x d n p (L q)
  rw [e2] at eq
  exact ⟨show normalUniformizingCoordinates n (originalBoxPos q)∈C.chart.source from e ▸ (hY _).1,
    (hY _).2.1.trans (congrArg C.chart e.symm),eq.trans (hY _).2.2.1,(lift q).2⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualOutgoingFilledNative
