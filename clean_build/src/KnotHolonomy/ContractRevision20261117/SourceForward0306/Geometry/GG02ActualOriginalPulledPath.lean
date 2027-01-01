import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25SeamMetric
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02LengthInfimum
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
theorem postedCurve_slots (hS : S.GeometryConditions) (p : Completion.Surface d.disk)
    (γ : ℝ→Model 4) (σ : ℝ→ASDGeometry.Complement S.completion)
    (off : ∀ t,γ t∈OffAxisSource n (S.atlas.charts p).chart)
    (post : ∀ t,(σ t).val=uniformizingMap S.completion n (S.atlas.charts p).chart (γ t))
    (t : ℝ) (hd : DifferentiableAt ℝ γ t) (u v : ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    S.metricData.metric.tensor (σ t)
      (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) σ t u) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) σ t v) =
      (m(p)) (γ t) ((fderiv ℝ γ t) u) ((fderiv ℝ γ t) v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let C := (S.atlas.charts p).chart
  let z : OffAxisSource (G:=S.completion) n C := ⟨γ t,off t⟩
  let J := coverBaseExtension S p (σ t)
  have e : σ=J ∘ γ := funext (fun w=>by
    change σ w=coverBaseExtension S p (σ t) (γ w)
    rw [coverBaseExtension_apply S p (σ t) (⟨γ w,off w⟩ : OffAxisSource (G:=S.completion) n C)]
    exact Subtype.ext (post w))
  have ev : σ =ᶠ[𝓝 t] J ∘ γ := by rw [e]
  have ed := ev.mfderiv_eq (I:=𝓘(ℝ,ℝ)) (I':=𝓡 4)
  rw [mfderiv_comp t ((coverBaseExtension_smoothAt S p (σ t) z).mdifferentiableAt (by simp))
    hd.mdifferentiableAt,mfderiv_eq_fderiv] at ed
  have ht (w : ℝ) : mfderiv 𝓘(ℝ,ℝ) (𝓡 4) σ t w = coverTangent n C z (fderiv ℝ γ t w) := by
    rw [←coverBaseExtension_mfderiv_apply S p (σ t) z]
    exact congrArg (fun L=>L w) ed
  have es : σ t=coverPoint n C z := Subtype.ext (post t)
  rw [ht,ht,es]
  exact original_chart_both_slot_pullback x d S hS p z _ _
theorem postedCurve_length (hS : S.GeometryConditions) (p : Completion.Surface d.disk)
    (γ : ℝ→Model 4) (σ : ℝ→ASDGeometry.Complement S.completion)
    (off : ∀ t,γ t∈OffAxisSource n (S.atlas.charts p).chart)
    (post : ∀ t,(σ t).val=uniformizingMap S.completion n (S.atlas.charts p).chart (γ t))
    (s e : ℝ) (hd : ∀ t∈uIcc s e,DifferentiableAt ℝ γ t) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (∫ t in s..e,Real.sqrt (S.metricData.metric.tensor (σ t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) σ t 1) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) σ t 1))) =
      ∫ t in s..e,Real.sqrt ((m(p)) (γ t) (deriv γ t) (deriv γ t)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  apply intervalIntegral.integral_congr; intro t ht
  exact congrArg Real.sqrt (postedCurve_slots x d S hS p γ σ off post t (hd t ht) 1 1)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.postedCurve_slots
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.postedCurve_length
