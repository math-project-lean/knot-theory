import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25RemovableAxisDifferential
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
open MeasureTheory
open GG26CanonicalFibre KnotHolonomy.FullContracts20261013.ASDNormalConventions
variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
variable {a : axisPlane} {r : ℝ} (f : C(axisBox a r,Model 4)) (post : axisBoxPosting x d S p₁ p₂ f)
local notation "U" => outgoingPuncture x d S p₁ (a:=a) (r:=r)




open GG21AdjointConjugation
local instance bundleCoeffNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance bundleCoeffNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance bundleOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance bundleOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
def trueGaugeDifferential (J : Model 4 → ActualModelEnd) (l : AdjointModel) (t : Model 4) :
    Model 4 →L[ℝ] AdjointModel :=
  (J t).comp ((ContinuousLinearMap.apply ℝ AdjointModel l).comp (actualReferenceCoverCoefficients S hS p₁ t)) -
  (ContinuousLinearMap.apply ℝ AdjointModel (J t l)).comp ((actualReferenceCoverCoefficients S hS p₂ (boxTotal f t)).comp (fderiv ℝ (boxTotal f) t))
include post in
theorem trueGaugeDifferential_cont (J : Model 4 → ActualModelEnd) (l : AdjointModel) (c : Model 4) (fit : boxFits a r c)
    (jc : ContinuousAt J c) (smooth : ContDiffAt ℝ ∞ (boxTotal f) c) :
    ContinuousAt (trueGaugeDifferential x d S p₁ p₂ hS f J l) c := by
  have pos := actualBox_post_at x d S p₁ p₂ f post c fit
  have A := (actualReferenceCoverCoefficients_smooth S hS p₁).continuousOn.continuousAt
    ((uniformizingSource_isOpen S.completion n C₁).mem_nhds pos.1.1)
  have B := ((actualReferenceCoverCoefficients_smooth S hS p₂).continuousOn.continuousAt
    ((uniformizingSource_isOpen S.completion n C₂).mem_nhds pos.2.1.1)).comp smooth.continuousAt
  have v : ContinuousAt (fun t => ContinuousLinearMap.apply ℝ AdjointModel (J t l)) c :=
    (ContinuousLinearMap.apply ℝ AdjointModel).continuous.continuousAt.comp (jc.clm_apply continuousAt_const)
  exact (jc.clm_comp (continuousAt_const.clm_comp A)).sub (v.clm_comp (B.clm_comp (smooth.fderiv_right (m:=∞) (by simp)).continuousAt))
include post in
theorem differentiate_glued_in_window (O : Set (Model 4)) (oo : IsOpen O) (J : Model 4 → ActualModelEnd)
    (jc : ContinuousOn J O) (fit : ∀ t∈O, boxFits a r t) (smooth : ∀ t∈O, ContDiffAt ℝ ∞ (boxTotal f) t)
    (reg : ∀ t∈O, normalProjection t ≠ 0 → ∀ l, DifferentiableAt ℝ (fun z => J z l) t)
    (law : ∀ t∈O, normalProjection t ≠ 0 → ∀ w l, fderiv ℝ (fun z=>J z l) t w =
       originalExtendedRHS x d S p₁ p₂ hS f J t w l) (c : Model 4) (hc : c∈O) (l : AdjointModel) :
    HasFDerivAt (fun t=>J t l) (trueGaugeDifferential x d S p₁ p₂ hS f J l c) c := by
  apply removable_physical_differential O oo _ _ (jc.clm_apply continuousOn_const) c hc
    (trueGaugeDifferential_cont x d S p₁ p₂ hS f post J l c (fit c hc) (jc.continuousAt (oo.mem_nhds hc)) (smooth c hc))
  intro t ht n
  have e : fderiv ℝ (fun z=>J z l) t = trueGaugeDifferential x d S p₁ p₂ hS f J l t := by
    apply ContinuousLinearMap.ext; intro w; exact law t ht n w l
  exact e ▸ (reg t ht n l).hasFDerivAt
#print axioms differentiate_glued_in_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
