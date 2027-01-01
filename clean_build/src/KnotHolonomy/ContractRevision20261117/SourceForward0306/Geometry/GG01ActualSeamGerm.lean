import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01ActualMatchedSeam
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25NativeTwoSidedInverse
noncomputable section
set_option autoImplicit false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
open Filter
open scoped _root_.Topology
variable (G : Completion.Geometry d.disk) (C : AdaptedNormalChart G)
def collarBase (z : EitherFilled x d n) :=
  (actualTwoCapOriginalPoint x d G (eitherParameter x d n z)).val
theorem collarBase_continuous : Continuous (collarBase x d n G) := by
  have h : Continuous (eitherParameter x d n) := by
    have ee : eitherParameter x d n = Sum.elim (fun z : ActualOutgoingFilledSeam x d n => Sum.inl z.val.1) (fun z : IncomingNativeFilledSeam x d n => Sum.inr z.val.1) := funext (fun z=>by cases z <;> rfl)
    rw [ee]; apply Continuous.sumElim
    · exact continuous_inl.comp (continuous_fst.comp continuous_subtype_val)
    · exact continuous_inr.comp (continuous_fst.comp continuous_subtype_val)
  exact continuous_subtype_val.comp ((actualTwoCapOriginalPoint_isOpenEmbedding x d G).continuous.comp h)
theorem actualSeam_selectedGerm (hn : 0<n) (z : MatchedFull x d n G C)
    (hp : ¬eitherBranch x d n z.val.1) :
    ∃ L : EitherFilled x d n → Model 4, L z.val.1=z.val.2 ∧ ContinuousAt L z.val.1 ∧
      (∀ᶠ y in 𝓝 z.val.1, L y ∈ OffAxisSource (G:=G) n C ∧
        uniformizingMap G n C (L y) = collarBase x d n G y) ∧
      ∀ᶠ w in 𝓝 z.val.2, ∀ y, uniformizingMap G n C w = collarBase x d n G y → L y=w := by
  let N := normalUniformizingCoordinates n
  let B := collarBase x d n G
  let k (y : EitherFilled x d n) := C.chart.symm (B y)
  have hN : N z.val.2 ∈ C.chart.source := z.property.1
  have hP : C.chart (N z.val.2)=B z.val.1 := z.property.2
  have hk : k z.val.1 = N z.val.2 := by
    change C.chart.symm (B z.val.1)=_
    rw [←hP,C.chart.left_inv hN]
  have ht : B z.val.1∈C.chart.target := hP ▸ C.chart.map_source hN
  have cb := (collarBase_continuous x d n G).continuousAt (x:=z.val.1)
  have ck : ContinuousAt k z.val.1 :=
    (C.chart.symm.continuousOn.continuousAt (C.chart.open_target.mem_nhds ht)).comp cb
  have off := fun h=>(hp ((matchedBranch x d n G C z).mpr h))
  obtain ⟨R,he,cr,r₁,r₂⟩ := GG25Canonical.positiveNativeUniformizing_smoothInverseGerm n hn z.val.2 off
  have cR : ContinuousAt R (k z.val.1) := hk ▸ cr.continuousAt
  let L := R ∘ k
  have cL : ContinuousAt L z.val.1 := cR.comp ck
  have eL : L z.val.1 = z.val.2 := by change R (k z.val.1)=_; rw [hk]; exact he
  refine ⟨L,eL,cL,?_,?_⟩
  · have r₁' : ∀ᶠ y in 𝓝 (k z.val.1), N (R y)=y := by rw [hk]; exact r₁
    have ee := ck.tendsto.eventually r₁'
    have ot : ∀ᶠ y in 𝓝 z.val.1,B y∈C.chart.target := cb.tendsto.eventually (C.chart.open_target.mem_nhds ht)
    have nz : ∀ᶠ y in 𝓝 z.val.1, normalProjection (L y)≠0 :=
      (normalProjection.continuous.continuousAt.comp cL).eventually_ne (by change normalProjection (L z.val.1) ≠ 0; rwa [eL])
    filter_upwards [ee,ot,nz] with y ey hy ny
    change N (L y)=k y at ey
    refine ⟨?_,?_⟩
    · rw [GG13.actualOffAxisSource_eq]
      exact ⟨show N (L y)∈C.chart.source from ey ▸ C.chart.map_target hy,ny⟩
    · change C.chart (N (L y))=B y; rw [ey]; exact C.chart.right_inv hy
  · have cn : Continuous N := normalUniformizingCoordinates_continuous n
    filter_upwards [r₂,cn.continuousAt.tendsto.eventually (C.chart.open_source.mem_nhds hN)] with w ew hw
    intro y e
    change R (C.chart.symm (B y))=w
    change C.chart (N w)=B y at e
    rw [←e,C.chart.left_inv hw]; exact ew
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualSeam_selectedGerm
