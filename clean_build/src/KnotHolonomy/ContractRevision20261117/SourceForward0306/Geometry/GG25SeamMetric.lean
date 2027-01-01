import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OriginalPuncturedRegularity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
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
local notation "N" => normalUniformizingCoordinates n
set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
theorem original_chart_both_slot_pullback (hS : S.GeometryConditions)
    (p : Completion.Surface d.disk) (z : OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart)
    (u v : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    S.metricData.metric.tensor (coverPoint n (S.atlas.charts p).chart z)
      (coverTangent n (S.atlas.charts p).chart z u) (coverTangent n (S.atlas.charts p).chart z v) =
      m(p) z.val u v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have h (C : AdaptedNormalChart S.completion) (e : C=S.metricData.normalCharts p)
      (z : OffAxisSource (G:=S.completion) n C) :
      S.metricData.metric.tensor (coverPoint n C z) (coverTangent n C z u) (coverTangent n C z v) =
        m(p) z.val u v := by
    subst C
    exact originalConeMetric_cover_pullback S.completion n hS.metric.1 S.metricData hS.metric.2.1 p z u v
  exact h _ (hS.atlasReduction.1 p) z

theorem original_box_metric_isometry (hS : S.GeometryConditions) {a : axisPlane} {r : ℝ}
    (f : C(axisBox a r,Model 4)) (post : axisBoxPosting x d S p₁ p₂ f)
    (z : Model 4) (hz : boxFits a r z) (hoff : normalProjection z ≠ 0) (u v : Model 4) :
    let g := boxTotal f
    m(p₂) (g z) (fderiv ℝ g z u) (fderiv ℝ g z v)=m(p₁) z u v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let g := boxTotal f
  have hp (y : Model 4) (hy : boxFits a r y) :
      y∈actualStrictTail S p₁ ∧ g y∈actualStrictTail S p₂ ∧ F₂ (g y)=F₁ y ∧
      (normalProjection (g y)=0 ↔ normalProjection y=0) := by
    have H := post (boxRestrict y hy)
    rw [boxPost_restrict] at H
    simpa only [g,boxTotal_on f y hy,boxRestrict,boxSplit] using H
  have ho₁ : z∈OffAxisSource (G:=S.completion) n C₁ := by
    rw [actualOffAxisSource_eq]; exact ⟨(hp z hz).1.1,hoff⟩
  have ho₂ : g z∈OffAxisSource (G:=S.completion) n C₂ := by
    rw [actualOffAxisSource_eq]; exact ⟨(hp z hz).2.1.1,fun e=>hoff ((hp z hz).2.2.2.mp e)⟩
  let z₁ : OffAxisSource (G:=S.completion) n C₁ := ⟨z,ho₁⟩
  let z₂ : OffAxisSource (G:=S.completion) n C₂ := ⟨g z,ho₂⟩
  let P := coverPoint n C₁ z₁
  let J₁ := coverBaseExtension S p₁ P
  let J₂ := coverBaseExtension S p₂ P
  have hc := actualBoxLift_punctured_smooth x d S p₁ p₂ hS.metric.1 f post z hz hoff
  have eg : J₂ ∘ g =ᶠ[𝓝 z] J₁ := by
    filter_upwards [(boxFits_open a r).mem_nhds hz,(S.atlas.charts p₁).offAxis_open.mem_nhds ho₁,
      (boxTotal_contAt f z hz).preimage_mem_nhds ((S.atlas.charts p₂).offAxis_open.mem_nhds ho₂)]
      with y hy h₁ h₂
    change coverBaseExtension S p₂ P (g y)=coverBaseExtension S p₁ P y
    rw [coverBaseExtension_apply S p₂ P ⟨g y,h₂⟩,coverBaseExtension_apply S p₁ P ⟨y,h₁⟩]
    exact Subtype.ext (hp y hy).2.2.1
  have eP : coverPoint n C₂ z₂=P := Subtype.ext (hp z hz).2.2.1
  have hd := eg.mfderiv_eq (I:=𝓘(ℝ,Model 4)) (I':=𝓡 4)
  rw [mfderiv_comp z ((coverBaseExtension_smoothAt S p₂ P z₂).mdifferentiableAt (by simp))
    (hc.contMDiffAt.mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at hd
  have eqT (w : Model 4) : coverTangent n C₂ z₂ (fderiv ℝ g z w) = coverTangent n C₁ z₁ w := by
    rw [←coverBaseExtension_mfderiv_apply S p₂ P z₂,←coverBaseExtension_mfderiv_apply S p₁ P z₁]
    have ht := congrArg (fun L=>L ((NormedSpace.fromTangentSpace (𝕜:=ℝ) z).symm w)) hd
    simpa [ContinuousLinearMap.comp_apply,tangentSpaceCast,J₁,J₂,g,z₁,z₂] using ht
  change m(p₂) z₂.val _ _=m(p₁) z₁.val u v
  rw [←original_chart_both_slot_pullback x d S hS p₂ z₂,←original_chart_both_slot_pullback x d S hS p₁ z₁,eqT,eqT]
  rw [eP]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.original_box_metric_isometry
