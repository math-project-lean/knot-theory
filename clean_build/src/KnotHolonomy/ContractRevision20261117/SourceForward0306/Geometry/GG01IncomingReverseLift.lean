import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01IncomingReverseBox
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ArbitrarySheetBox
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
def unkCov {a : unknotPlane} {r : ℝ} (q : Metric.ball a r × fullDisk r) :
    Metric.ball a r × fullDisk r := (q.1,capDiskProj n q.2)
theorem unkCov_cont {a : unknotPlane} {r : ℝ} : Continuous (unkCov n (a:=a) (r:=r)) := by
  have hc : Continuous (coverMap n) := by
    have Hc := normalProjection.continuous.comp ((normalUniformizingCoordinates_continuous n).comp normalInclusion.continuous)
    exact Hc.congr (fun z => by simp only [Function.comp_apply,normalProjection_normalUniformizingCoordinates,original_normalProjection_inclusion])
  apply continuous_fst.prodMk
  exact ((hc.comp continuous_subtype_val).comp continuous_snd).subtype_mk _
include hn in
theorem actualIncomingReverseLift (a : unknotPlane) (p : UnitS3 × capAttachmentTimeOpen x d)
    (cp : incomingCapAmbient x d p=a.val) (op : originalCollarAmbient x d G false p∈C.chart.target) :
    ∃ r : ℝ, ∃ hr : 0<r, ∃ k : C(Metric.ball a r × fullDisk r,UnitS3 × capAttachmentTimeOpen x d),
      (∀ q,incomingCapAmbient x d (k q)=unkPos q) ∧
      ∀ (b : Metric.ball a r) (v : puncturedNativeDisk r) (s : Model 4),s∈uniformizingSource G n C →
        uniformizingMap G n C s=originalCollarAmbient x d G false
          (k (b,capDiskProj n (capDiskIncl v))) →
        ∃ L : C(Metric.ball a r × fullDisk r,Model 4),
          L (b,capDiskIncl v)=s ∧ ∀ q,
          L q∈uniformizingSource G n C ∧ uniformizingMap G n C (L q)=originalCollarAmbient x d G false (k (unkCov n q)) ∧
          (normalProjection (L q)=0 ↔ q.2.val=0) := by
  obtain ⟨r,hr,k,Y,hk⟩ := actualIncomingReverseBase x d G C a p cp op
  let X := Metric.ball a r × fullDisk r
  let D := unkCov n (a:=a) (r:=r)
  let h : C(X,E2) := ⟨fun q=>normalProjection (Y q),normalProjection.continuous.comp Y.continuous⟩
  refine ⟨r,hr,k,fun q=>(hk q).1,?_⟩
  intro b v s hs eq
  let q₀ : X := (b,capDiskIncl v)
  have en : normalUniformizingCoordinates n s=Y (D q₀) :=
    C.chart.injOn hs (hk _).2.1 (eq.trans (hk _).2.2.1.symm)
  have ew := congrArg normalProjection en
  rw [normalProjection_normalUniformizingCoordinates] at ew
  change coverMap n (normalProjection s)=h (D q₀) at ew
  have nz : normalProjection s ≠ 0 := by
    intro hz
    have h0 : h (D q₀)=0 := by rw [←ew,hz]; simp [coverMap]
    exact v.property.1 ((actualNormalCover_eq_zero_iff n v.val).mp ((hk _).2.2.2.1.mp h0))
  let w : puncturedNativeDisk 1 := ⟨normalProjection s,nz,by rw [←coverMap_norm n (normalProjection s),ew]; exact (hk _).2.2.2.2⟩
  obtain ⟨f,hv,hf⟩ := exists_arbitraryFilledNativeBoxLift a r hr n hn r 1 h (fun q=>(hk q).2.2.2.1) (fun q=>(hk q).2.2.2.2) b v w ew
  have cD := unkCov_cont n (a:=a) (r:=r)
  let L : C(X,Model 4) := ⟨fun q=> Y (D q)-normalInclusion (h (D q))+normalInclusion (f q),
    ((Y.continuous.comp cD).sub (normalInclusion.continuous.comp (h.continuous.comp cD))).add (normalInclusion.continuous.comp f.continuous)⟩
  have nf (q) : normalUniformizingCoordinates n (L q)=Y (D q) := by
    change normalUniformizingCoordinates n (Y (D q)-normalInclusion (h (D q))+normalInclusion (f q))=_
    simp only [normalUniformizingCoordinates,map_add,map_sub,original_normalProjection_inclusion,original_tangentialProjection_normalInclusion,sub_zero,add_zero]
    change tangentialProjection _+normalInclusion (coverMap n (h (D q)-h (D q)+f q))=_
    rw [sub_self,zero_add,(hf q).1]; exact original_native_decomposition _
  have pr (q) : normalProjection (L q)=f q := by
    change normalProjection (_-normalInclusion _+normalInclusion _)=_
    simp only [map_add,map_sub,original_normalProjection_inclusion]; change h _-h _+_=_
    rw [sub_self,zero_add]
  refine ⟨L,?_,?_⟩
  · change Y (D q₀)-normalInclusion (h (D q₀))+normalInclusion (f q₀)=s
    rw [show f q₀=normalProjection s from hv,←ew,←en]
    change tangentialProjection s+normalInclusion _-normalInclusion _+normalInclusion _=s
    rw [add_sub_cancel_right,original_native_decomposition]
  · intro q
    change normalUniformizingCoordinates n (L q)∈C.chart.source ∧ C.chart (normalUniformizingCoordinates n (L q))=_ ∧ _
    rw [nf,pr]; exact ⟨(hk _).2.1,(hk _).2.2.1,(hf _).2⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualIncomingReverseLift
