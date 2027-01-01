import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25BundledPhysicalGaugeDifferential

set_option maxHeartbeats 8000000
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
local instance columnSmoothNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance columnSmoothNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance columnOneSmoothNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance columnOneSmoothNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
theorem full_operator_of_columns (J : Model 4 → ActualModelEnd) (W : Set (Model 4)) (k : ℕ)
    (each : ∀ l, ContDiffOn ℝ k (fun t=> J t l) W) : ContDiffOn ℝ k J W := by
  classical
  let b := Module.finBasis ℝ AdjointModel
  let T := fun i => (b.coord i).toContinuousLinearMap
  let M := fun t : Model 4 => ∑ i, (T i).smulRight (J t (b i))
  have sm : ContDiffOn ℝ k M W := by
    apply ContDiffOn.sum; intro i _
    exact ((ContinuousLinearMap.smulRightL ℝ AdjointModel AdjointModel) (T i)).contDiff.comp_contDiffOn (each (b i))
  apply sm.congr; intro t ht; apply ContinuousLinearMap.ext; intro l
  change J t l = (∑ i, (T i).smulRight (J t (b i))) l
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply]
  change J t l = ∑ i, b.repr l i • J t (b i)
  simpa only [map_sum,map_smul] using congrArg (J t) (b.sum_repr l).symm
include post in
theorem original_operator_bootstrap (J : Model 4 → ActualModelEnd) (W : Set (Model 4)) (ow : IsOpen W)
    (cj : ContinuousOn J W) (fit : ∀ y∈W, boxFits a r y)
    (sm : ∀ y∈W, ContDiffAt ℝ ∞ (boxTotal f) y)
    (der : ∀ y∈W, ∀ l, HasFDerivAt (fun z=>J z l) (trueGaugeDifferential x d S p₁ p₂ hS f J l y) y) :
    ContDiffOn ℝ ∞ J W := by
  apply contDiffOn_infty.mpr; intro k
  induction k with
  | zero => exact contDiffOn_zero.mpr cj
  | succ k ih =>
    apply full_operator_of_columns; intro l
    apply (contDiffOn_succ_iff_fderiv_of_isOpen (n:=k) ow).mpr
    refine ⟨fun y hy => (der y hy l).differentiableAt.differentiableWithinAt,by simp,?_⟩
    intro y hy; apply ContDiffAt.contDiffWithinAt
    have pos := actualBox_post_at x d S p₁ p₂ f post y (fit y hy)
    have A := ((actualReferenceCoverCoefficients_smooth S hS p₁) _ pos.1.1).contDiffAt ((uniformizingSource_isOpen S.completion n C₁).mem_nhds pos.1.1)
    have B := (((actualReferenceCoverCoefficients_smooth S hS p₂) _ pos.2.1.1).contDiffAt ((uniformizingSource_isOpen S.completion n C₂).mem_nhds pos.2.1.1)).comp y (sm y hy)
    have j := (ih y hy).contDiffAt (ow.mem_nhds hy)
    have v : ContDiffAt ℝ k (fun t => ContinuousLinearMap.apply ℝ AdjointModel (J t l)) y :=
      (ContinuousLinearMap.apply ℝ AdjointModel : AdjointModel →L[ℝ] ActualModelEnd →L[ℝ] AdjointModel).contDiff.contDiffAt.comp (f:=fun t => J t l) y (j.clm_apply (contDiffAt_const (c:=l)))
    have target : ContDiffAt ℝ k (trueGaugeDifferential x d S p₁ p₂ hS f J l) y :=
      (j.clm_comp (contDiffAt_const.clm_comp (A.of_le (by simp)))).sub (v.clm_comp ((B.of_le (by simp)).clm_comp (((sm y hy).fderiv_right (m:=∞) (by simp)).of_le (by simp))))
    apply target.congr_of_eventuallyEq
    filter_upwards [ow.mem_nhds hy] with z hz; exact (der z hz l).fderiv
#print axioms original_operator_bootstrap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
