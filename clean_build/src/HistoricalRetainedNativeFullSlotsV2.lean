import HistoricalPostedFullSlots
set_option maxHeartbeats 2500000
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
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
open KnotHolonomy.ContractRevision20261110
open SourceActualTwoCapMetricPieces001 SourceActualTwoCapShrunkCover

theorem retainedParameter732_both_slots (hS : S.GeometryConditions) (β : ℝ)
    (p : Completion.Surface d.disk) (y : P → Model 4)
    (l : P → retainedOriginalComplementOpen x d S.completion β)
    (off : ∀ t,y t∈OffAxisSource n (S.atlas.charts p).chart)
    (post : ∀ t,(actualRetainedOriginalPoint x d n S β (l t)).val=
      uniformizingMap S.completion n (S.atlas.charts p).chart (y t))
    (t : P) (hy : DifferentiableAt ℝ y t) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    MDifferentiableAt 𝓘(ℝ,P) (𝓡 4) l t → ∀ u v : P,
      actualRetainedMetricTensor x d n S β (l t)
        (mfderiv 𝓘(ℝ,P) (𝓡 4) l t u) (mfderiv 𝓘(ℝ,P) (𝓡 4) l t v) =
      (m(p)) (y t) (fderiv ℝ y t u) (fderiv ℝ y t v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hl u v
  let F := actualRetainedOriginalPoint x d n S β
  have h := postedParameter732_both_slots x d S hS p y (F ∘ l) off post t hy u v
  rw [mfderiv_comp t ((actualRetainedOriginalPoint_smooth x d n S β).contMDiffAt.mdifferentiableAt (by simp)) hl] at h
  rw [actualRetainedMetricTensor_apply]
  exact h
#print axioms retainedParameter732_both_slots
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
