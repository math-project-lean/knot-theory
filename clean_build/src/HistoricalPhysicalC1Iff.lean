import HistoricalUnconditionalSignedRetainedSlots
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

open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap
local notation "chart(" p ")" => (S.atlas.charts p).chart
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001


open GP01 KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open KnotHolonomy.Dots.Development.ImmersedCobordism Completion

open GG06

theorem retainedOriginalLift_C1_iff (hn : 0<n) (p : Completion.Surface d.disk)
    (g : ℝ → Model 4) (c : ℝ) (off : ∀ t,g t∈OffAxisSource (G:=S.completion) n (chart(p)))
    (cg : ContinuousAt g c) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ContDiffAt ℝ 1 g c ↔
    ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (fun t=>uniformizingMap S.completion n (chart(p)) (g t)) c := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  constructor
  · intro hg
    have hz : normalProjection (g c) ≠ 0 := by
      have hh := off c
      rw [GG13.actualOffAxisSource_eq] at hh
      exact hh.2
    have sn := (normalUniformizingCoordinates_contDiffAt n hz).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
    have sc := ((chart(p)).smooth.contMDiffAt ((chart(p)).chart.open_source.mem_nhds (off c).1)).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
    exact sc.comp c ((sn.comp c hg).contMDiffAt)
  · exact retainedOriginalLift_C1_recognition x d S hn p g c off cg
#print axioms retainedOriginalLift_C1_iff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
