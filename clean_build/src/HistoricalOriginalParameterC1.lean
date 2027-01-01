import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01ActualAmbientBandDiffeomorph
import HistoricalPhysicalC1Recognition
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG24 GG01 GG13CoverNative
universe u


open GG13
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)

set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)


open GG25Canonical MeasureTheory

open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap
local notation "chart(" p ")" => (S.atlas.charts p).chart
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001


open GP01 KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open KnotHolonomy.Dots.Development.ImmersedCobordism Completion
private theorem postedPhysicalC1ThroughOriginalOpen {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (U : TopologicalSpace.Opens M) (f : ℝ → U) (h : ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) 1 (Subtype.val ∘ f)) :
    ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) 1 f := by
  intro t
  have hh : ContMDiffWithinAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (Subtype.val ∘ f) Set.univ t :=
    (h t).contMDiffWithinAt
  have eqv : ContMDiffWithinAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (Subtype.val ∘ f) Set.univ t ↔
      ContMDiffWithinAt 𝓘(ℝ,ℝ) (𝓡 4) 1 f Set.univ t :=
    ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff f Set.univ t
  exact contMDiffWithinAt_univ.mp (eqv.mp hh)
#print axioms postedPhysicalC1ThroughOriginalOpen

theorem postedLiteralBothOriginalParametersC1 (p : Completion.Surface d.disk) (side : Bool)
    (γ : ℝ→Model 4) (k : ℝ→UnitS3 × capAttachmentTimeOpen x d)
    (off : ∀ t,γ t∈OffAxisSource n (chart(p)))
    (eq : ∀ t,originalCollarAmbient x d S.completion side (k t)=uniformizingMap S.completion n (chart(p)) (γ t))
    (hc : ContDiff ℝ 1 γ) :
    ContMDiff 𝓘(ℝ,ℝ) ambientEndModel 1 k := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let F := actualOriginalSideBandDiffeomorph x d S.completion side
  let K := F ∘ k
  let B := actualOriginalSideBand x d S.completion side
  let P := capAttachmentOriginalPiece x d S.completion
  have smooth : ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) 1 (fun t=>(K t).val.val) := by
    intro t
    let v : OffAxisSource (G:=S.completion) n (chart(p)) := ⟨γ t,off t⟩
    let b := coverPoint n (chart(p)) v
    let J := coverBaseExtension S p b
    have hj := ((coverBaseExtension_smoothAt S p b v).of_le (by simp)).comp t hc.contMDiff.contMDiffAt
    have hi : ContMDiffAt (𝓡 4) (𝓡 4) 1 (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d.disk) (J (γ t)) := (actualComplement_inclusion_contMDiff S.completion (J (γ t))).of_le (by simp)
    apply (hi.comp t hj).congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro w
    change originalCollarAmbient x d S.completion side (k w)=(coverBaseExtension S p b (γ w)).val
    rw [coverBaseExtension_apply S p b (⟨γ w,off w⟩ : OffAxisSource (G:=S.completion) n (chart(p)))]
    exact eq w
  have cp : ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) 1 (fun t=>(K t).val) := postedPhysicalC1ThroughOriginalOpen P (fun t=>(K t).val) smooth
  have cb : ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) 1 K := postedPhysicalC1ThroughOriginalOpen B K cp
  have h := (F.symm.contMDiff.of_le (by simp)).comp cb
  exact h.congr (fun t=>(F.symm_apply_apply (k t)).symm)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.postedLiteralBothOriginalParametersC1
