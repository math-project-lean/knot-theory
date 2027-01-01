import HistoricalActualPostingPointsV2
set_option maxHeartbeats 2500000
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam punctBox axisPlane
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology
def restricted755_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (E : X ≃ₜ Y) (B : Set Y) : (E ⁻¹' B) ≃ₜ B where
  toFun := fun q => ⟨E q.val,q.property⟩
  invFun := fun v => ⟨E.symm v.val,by simpa only [Set.mem_preimage,E.apply_symm_apply] using v.property⟩
  left_inv := fun q => Subtype.ext (E.symm_apply_apply q.val)
  right_inv := fun v => Subtype.ext (E.apply_symm_apply v.val)
  continuous_toFun := (E.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (E.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem outgoing755_actual_signed_posting
    (hn : 0<n) (hS : S.GeometryConditions) (pos : PositiveNormalConvention S) (β : ℝ)
    (p : Completion.Surface d.disk) (a : axisPlane)
    (ha : a.val∈(S.atlas.charts p).chart.chart.source)
    (hp : (S.atlas.charts p).chart.chart a.val∈range (originalCollarAmbient x d S.completion true)) :
    ∃ r : ℝ,0<r ∧ ∃ U : Set (ActualOutgoingFilledSeam x d n),IsOpen U ∧
    ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,
      let B : Set U := {v | v.val.val.1.2.val < β}
      let F := restricted755_homeomorph E B
      ∃ cap : (E ⁻¹' B) → outgoingComplementOpen x d,
      ∃ ret : B → retainedOriginalComplementOpen x d S.completion β,
        (∀ q,(cap q).val=capAttachmentCapPoint x d (E q.val).val.val.1) ∧
        (∀ q,outgoingComplementInclusion x d S.completion (cap q)=
          retainedOriginalComplementInclusion x d S.completion β (ret (F q))) := by
  obtain ⟨r,hr,U,hu,E,H,inv,_,_⟩ := (GG01Data.ofActual x d n hn S hS pos).outgoing p a ha hp
  refine ⟨r,hr,U,hu,E,?_⟩
  let B : Set U := {v | v.val.val.1.2.val < β}
  have regular (v : U) : (v.val.val).2 ∉ range (capBranchInclusion x d n) := by
    simpa only [E.apply_symm_apply] using (H (E.symm v)).1
  let cap : (E ⁻¹' B) → outgoingComplementOpen x d := fun q =>
    ⟨capAttachmentCapPoint x d (E q.val).val.val.1,actualOutgoingFilledRegularCap x d n (E q.val).val (regular (E q.val))⟩
  let ret : B → retainedOriginalComplementOpen x d S.completion β := fun v =>
    outgoing755_retainedPoint x d S.completion n β v.val.val (regular v.val) v.property
  refine ⟨cap,ret,(fun _ => rfl),?_⟩
  intro q
  exact outgoing755_literal_cap_retained_post x d S.completion n β (E q.val).val (regular (E q.val)) q.property

theorem incoming755_actual_signed_posting
    (hn : 0<n) (hS : S.GeometryConditions) (pos : PositiveNormalConvention S) (β : ℝ)
    (p : Completion.Surface d.disk) (a : axisPlane)
    (ha : a.val∈(S.atlas.charts p).chart.chart.source)
    (hp : (S.atlas.charts p).chart.chart a.val∈range (originalCollarAmbient x d S.completion false)) :
    ∃ r : ℝ,0<r ∧ ∃ U : Set (IncomingNativeFilledSeam x d n),IsOpen U ∧
    ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,
      let B : Set U := {v | v.val.val.1.2.val < β}
      let F := restricted755_homeomorph E B
      ∃ cap : (E ⁻¹' B) → incomingComplementOpen,
      ∃ ret : B → retainedOriginalComplementOpen x d S.completion β,
        (∀ q,(cap q).val=incomingAttachmentCapPoint x d (E q.val).val.val.1) ∧
        (∀ q,incomingComplementInclusion x d S.completion (cap q)=
          retainedOriginalComplementInclusion x d S.completion β (ret (F q))) := by
  obtain ⟨r,hr,U,hu,E,H,inv,_,_⟩ := (GG01Data.ofActual x d n hn S hS pos).incoming p a ha hp
  refine ⟨r,hr,U,hu,E,?_⟩
  let B : Set U := {v | v.val.val.1.2.val < β}
  have regular (v : U) : (v.val.val).2 ≠ 0 := by
    simpa only [E.apply_symm_apply] using (H (E.symm v)).1
  let cap : (E ⁻¹' B) → incomingComplementOpen := fun q =>
    ⟨incomingAttachmentCapPoint x d (E q.val).val.val.1,actualIncomingFilledRegularCap x d S.completion n (E q.val).val (regular (E q.val))⟩
  let ret : B → retainedOriginalComplementOpen x d S.completion β := fun v =>
    incoming755_retainedPoint x d S.completion n β v.val.val (regular v.val) v.property
  refine ⟨cap,ret,(fun _ => rfl),?_⟩
  intro q
  exact incoming755_literal_cap_retained_post x d S.completion n β (E q.val).val (regular (E q.val)) q.property
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
