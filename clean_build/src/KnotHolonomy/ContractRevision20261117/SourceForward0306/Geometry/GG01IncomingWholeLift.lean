import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01ActualCollarBox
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
def boxPower {a : axisPlane} {R : ℝ} (q : Metric.ball a R × fullDisk R) :
    Metric.ball a R × fullDisk R := (q.1,capDiskProj n q.2)
theorem boxPower_continuous {a : axisPlane} {R : ℝ} : Continuous (boxPower n (a:=a) (R:=R)) := by
  have cc : Continuous (coverMap n) := by
    have Hc := normalProjection.continuous.comp ((normalUniformizingCoordinates_continuous n).comp normalInclusion.continuous)
    exact Hc.congr (fun z => by simp only [Function.comp_apply,normalProjection_normalUniformizingCoordinates,original_normalProjection_inclusion])
  apply continuous_fst.prodMk
  exact ((cc.comp continuous_subtype_val).comp continuous_snd).subtype_mk _
include hn in
theorem actualIncomingWholeLift (a : axisPlane) (ha : a.val∈C.chart.source)
    (hp : C.chart a.val∈range (originalCollarAmbient x d G false)) :
    ∃ R : ℝ, ∃ hR : 0<R, ∀ (v : puncturedNativeDisk R) (s : IncomingNativeFilledSeam x d n),
      originalCollarAmbient x d G false s.val.1=uniformizingMap G n C
        (originalBoxPos (⟨a,Metric.mem_ball_self hR⟩,capDiskIncl v)) →
      ∃ L : C(Metric.ball a R × fullDisk R,IncomingNativeFilledSeam x d n),
        L (⟨a,Metric.mem_ball_self hR⟩,capDiskIncl v)=s ∧ ∀ q,
          originalBoxPos q ∈ uniformizingSource G n C ∧
          originalCollarAmbient x d G false (L q).val.1=uniformizingMap G n C (originalBoxPos q) ∧
          ((L q).val.2=0 ↔ q.2.val=0) := by
  obtain ⟨R,hR,k,hk⟩ := actualOriginalSeamBox x d G C false a ha hp
  let B := Metric.ball a R
  let X := B × fullDisk R
  let A : B := ⟨a,Metric.mem_ball_self hR⟩
  let D := boxPower n (a:=a) (R:=R)
  let P (q : X) := incomingAttachmentCapPoint x d (k q)
  have cP : Continuous P := (incomingAttachmentCapPoint_isOpenEmbedding x d).continuous.comp k.continuous
  let h : C(X,E2) := ⟨fun q=>unknotNormalReadout (P q).val,unknotNormalReadout.continuous.comp (continuous_subtype_val.comp cP)⟩
  have pair (q : X) : h q=0 ↔ q.2.val=0 := by
    change unknotNormalReadout (P q).val=0 ↔ _
    rw [unknotNormalReadout_eq_zero_iff]
    exact (actualIncomingAttachment_divisor_iff x d G (k q)).trans (hk q).2.2
  let M := ‖unknotNormalReadout‖+1
  have bound (q : X) : ‖h q‖<M := by
    have hb : ‖(P q).val‖<1 := by
      have hh : (P q).val ∈ Metric.ball 0 1 := (P q).property
      simpa only [Metric.mem_ball,dist_zero_right] using hh
    have hh := unknotNormalReadout.le_opNorm (P q).val
    have hle := mul_le_mul_of_nonneg_left hb.le (norm_nonneg unknotNormalReadout)
    change ‖unknotNormalReadout (P q).val‖ < ‖unknotNormalReadout‖+1; linarith
  have jn (q : X) : normalUniformizingCoordinates n (originalBoxPos q)=originalBoxPos (D q) :=
    join_cov (q.1.val,q.2.val)
  refine ⟨R,hR,?_⟩
  intro v s es
  let c : X := (A,capDiskIncl v)
  have ep (q : X) : originalCollarAmbient x d G false (k (D q))=uniformizingMap G n C (originalBoxPos q) := by
    change _=C.chart (normalUniformizingCoordinates n _); rw [jn]; exact (hk _).2.1
  have es' : s.val.1=k (D c) :=
    (originalCollar_embedding x d G false).injective (es.trans (ep c).symm)
  have eh : coverMap n s.val.2 = h (D c) := by
    rw [s.property]; exact congrArg (fun p=>unknotNormalReadout (incomingAttachmentCapPoint x d p).val) es'
  have nz : s.val.2 ≠ 0 := by
    intro hz
    have h0 : h (D c)=0 := by rw [←eh,hz]; simp [coverMap]
    exact v.property.1 ((actualNormalCover_eq_zero_iff n v.val).mp ((pair _).mp h0))
  have sb : ‖s.val.2‖<M := by rw [←coverMap_norm n s.val.2,eh]; exact bound _
  let w : puncturedNativeDisk M := ⟨s.val.2,nz,sb⟩
  obtain ⟨f,hv,hf⟩ := exists_filledNativeBoxLift a R hR n hn R M h pair bound v w eh
  let L (q : X) : IncomingNativeFilledSeam x d n := ⟨(k (D q),f q),(hf q).1⟩
  have cL : Continuous L := ((k.continuous.comp (boxPower_continuous n)).prodMk f.continuous).subtype_mk _
  exact ⟨⟨L,cL⟩,Subtype.ext (Prod.ext es'.symm hv),fun q=> ⟨show normalUniformizingCoordinates n (originalBoxPos q)∈C.chart.source from (jn q) ▸ (hk _).1,ep q,(hf q).2⟩⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualIncomingWholeLift
