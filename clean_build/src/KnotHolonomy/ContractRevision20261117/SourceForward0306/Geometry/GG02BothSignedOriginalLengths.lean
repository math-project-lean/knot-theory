import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02ActualOriginalPulledPath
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
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u


open GG13 GG14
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

theorem incomingActualOriginalLength (hn : 0<n) (hS : S.GeometryConditions) (hPositive : PositiveNormalConvention S)
    (p : Completion.Surface d.disk) (a : axisPlane) (ha : a.val∈(chart(p)).chart.source)
    (hp : (chart(p)).chart a.val∈range (originalCollarAmbient x d S.completion false)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∃ r : ℝ,0<r ∧ ∃ U : Set (IncomingNativeFilledSeam x d n),IsOpen U ∧
    ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,∀ η : ℝ→U,
    ∃ σ : ℝ→ASDGeometry.Complement S.completion,
    (∀ t,(σ t).val=originalCollarAmbient x d S.completion false (η t).val.val.1 ∧
      (σ t).val=uniformizingMap S.completion n (chart(p)) (origPunctPos (E.symm (η t)))) ∧
    ∀ s e : ℝ, (∀ t∈uIcc s e,DifferentiableAt ℝ (fun u=>origPunctPos (E.symm (η u))) t) →
      (∫ t in s..e,Real.sqrt (S.metricData.metric.tensor (σ t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) σ t 1) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) σ t 1))) =
      ∫ t in s..e,Real.sqrt ((m(p)) (origPunctPos (E.symm (η t))) (deriv (fun u=>origPunctPos (E.symm (η u))) t)
        (deriv (fun u=>origPunctPos (E.symm (η u))) t)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let D := GG01Data.ofActual x d n hn S hS hPositive
  obtain ⟨r,hr,U,hU,E,base,inv,_,_⟩ := D.incoming p a ha hp
  refine ⟨r,hr,U,hU,E,?_⟩
  intro η
  let γ := fun t=>origPunctPos (E.symm (η t))
  have off (t) : γ t∈OffAxisSource n (chart(p)) := (base _).2.1
  let σ (t : ℝ) := coverPoint n (chart(p)) ⟨γ t,off t⟩
  refine ⟨σ,fun t=>⟨inv _,rfl⟩,?_⟩
  intro s e hd
  exact postedCurve_length x d S hS p γ σ off (fun _=>rfl) s e hd

theorem outgoingActualOriginalLength (hn : 0<n) (hS : S.GeometryConditions) (hPositive : PositiveNormalConvention S)
    (p : Completion.Surface d.disk) (a : axisPlane) (ha : a.val∈(chart(p)).chart.source)
    (hp : (chart(p)).chart a.val∈range (originalCollarAmbient x d S.completion true)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∃ r : ℝ,0<r ∧ ∃ U : Set (ActualOutgoingFilledSeam x d n),IsOpen U ∧
    ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,∀ η : ℝ→U,
    ∃ σ : ℝ→ASDGeometry.Complement S.completion,
    (∀ t,(σ t).val=originalCollarAmbient x d S.completion true (η t).val.val.1 ∧
      (σ t).val=uniformizingMap S.completion n (chart(p)) (origPunctPos (E.symm (η t)))) ∧
    ∀ s e : ℝ, (∀ t∈uIcc s e,DifferentiableAt ℝ (fun u=>origPunctPos (E.symm (η u))) t) →
      (∫ t in s..e,Real.sqrt (S.metricData.metric.tensor (σ t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) σ t 1) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) σ t 1))) =
      ∫ t in s..e,Real.sqrt ((m(p)) (origPunctPos (E.symm (η t))) (deriv (fun u=>origPunctPos (E.symm (η u))) t)
        (deriv (fun u=>origPunctPos (E.symm (η u))) t)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let D := GG01Data.ofActual x d n hn S hS hPositive
  obtain ⟨r,hr,U,hU,E,base,inv,_,_⟩ := D.outgoing p a ha hp
  refine ⟨r,hr,U,hU,E,?_⟩
  intro η
  let γ := fun t=>origPunctPos (E.symm (η t))
  have off (t) : γ t∈OffAxisSource n (chart(p)) := (base _).2.1
  let σ (t : ℝ) := coverPoint n (chart(p)) ⟨γ t,off t⟩
  refine ⟨σ,fun t=>⟨inv _,rfl⟩,?_⟩
  intro s e hd
  exact postedCurve_length x d S hS p γ σ off (fun _=>rfl) s e hd
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.incomingActualOriginalLength
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.outgoingActualOriginalLength
