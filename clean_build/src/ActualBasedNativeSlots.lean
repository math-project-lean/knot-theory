import ActualFullSignedWindow
import HistoricalActualPostingPointsV2
import HistoricalNativeVelocity
set_option maxHeartbeats 2500000
set_option allowUnsafeReducibility true in
attribute [local reducible] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.ActualOutgoingFilledSeam KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.punctBox KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.axisPlane
set_option warn.classDefReducibility false in
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingNativeSeamTopology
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
theorem outgoing775_based_native_slots
    (hn : 0<n) (hS : S.GeometryConditions) (pos : PositiveNormalConvention S)
    (p : Completion.Surface d.disk) (a : axisPlane)
    (ha : a.val∈(S.atlas.charts p).chart.chart.source)
    (hp : (S.atlas.charts p).chart.chart a.val∈range (originalCollarAmbient x d S.completion true)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∃ r : ℝ,0<r ∧ ∃ U : Set (ActualOutgoingFilledSeam x d n),IsOpen U ∧
    ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,
    ∃ H : ∀ q,(E q).val.val.2∉range (capBranchInclusion x d n) ∧
      origPunctPos q∈OffAxisSource n (S.atlas.charts p).chart ∧
      originalCollarAmbient x d S.completion true (E q).val.val.1=
        uniformizingMap S.completion n (S.atlas.charts p).chart (origPunctPos q),
    ∀ β : ℝ,
    let A := {q | (E q).val.val.1.2.val < β}
    let ret : A → retainedOriginalComplementOpen x d S.completion β := fun q =>
      outgoing755_retainedPoint x d S.completion n β (E q.val).val (H q.val).1 q.property
    ∀ (η : ℝ → A) (t : ℝ), ContinuousAt η t →
    let y := fun s=>origPunctPos (η s).val
    (ContDiffAt ℝ 1 y t ↔ ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (ret ∘ η) t) ∧
    (ContDiffAt ℝ 1 y t → ∀ u v : ℝ,
      actualRetainedMetricTensor x d n S β (ret (η t))
        (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (ret ∘ η) t u) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (ret ∘ η) t v)=
      actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
        (y t) (fderiv ℝ y t u) (fderiv ℝ y t v)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨r,hr,U,hU,E,H,_,_,_⟩ := GG01.outgoing763_full_signed_window x d n hn S hS pos p a ha hp
  refine ⟨r,hr,U,hU,E,H,?_⟩
  intro β A ret η t ct y
  have off (s) : y s∈OffAxisSource n (S.atlas.charts p).chart := (H (η s).val).2.1
  have post (s) : (actualRetainedOriginalPoint x d n S β (ret (η s))).val=
      uniformizingMap S.completion n (S.atlas.charts p).chart (y s) := (H (η s).val).2.2
  have cy : ContinuousAt y t := origPunctPos_continuous.continuousAt.comp (continuous_subtype_val.continuousAt.comp ct)
  have phy := retainedOriginalLift_C1_iff x d S hn p y t off cy
  have eq : (fun s=>uniformizingMap S.completion n (S.atlas.charts p).chart (y s))=
      (fun s=>(ret (η s)).val.val.val) := funext (fun s=>(post s).symm)
  rw [eq] at phy
  have iffret : ContDiffAt ℝ 1 y t ↔ ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (ret ∘ η) t := by
    constructor
    · intro hy
      apply originalOpen739_C1At (retainedOriginalComplementOpen x d S.completion β) (ret ∘ η) t
      apply originalOpen739_C1At (originalComplementOpen x d S.completion) (fun s=>(ret (η s)).val) t
      apply originalOpen739_C1At (capAttachmentOriginalPiece x d S.completion) (fun s=>(ret (η s)).val.val) t
      exact phy.mp hy
    · intro ht
      apply phy.mpr
      have h1 := (contMDiff_subtype_val ((ret ∘ η) t)).comp t ht
      have h2 := (contMDiff_subtype_val ((ret (η t)).val)).comp t h1
      exact (contMDiff_subtype_val ((ret (η t)).val.val)).comp t h2
  refine ⟨iffret,?_⟩
  intro hy u v
  exact retainedParameter732_both_slots x d S hS β p y (ret ∘ η) off post t
    (hy.differentiableAt (by simp)) ((iffret.mp hy).mdifferentiableAt (by simp)) u v
#print axioms outgoing775_based_native_slots
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
