import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualTripleAxisCocycle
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




open GG21AdjointConjugation
local instance gramTrueNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance gramTrueNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance gramTrueOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance gramTrueOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open scoped InnerProductSpace
theorem two_parallel_gram_constant (P : PhysicalOutgoingWindow x d S p₁ p₂ hS hAb anchor a)
    (W : Set (Model 4)) (ow : IsOpen W) (cw : Convex ℝ W) (sub : W ⊆ P.W)
    (X Y : Model 4 → AdjointModel) (dx : ∀ t∈W, DifferentiableAt ℝ X t) (dy : ∀ t∈W, DifferentiableAt ℝ Y t)
    (px : ∀ t∈W, ∀ w, fderiv ℝ X t w + actualReferenceCoverCoefficients S hS p₂ (boxTotal P.base t) (fderiv ℝ (boxTotal P.base) t w) (X t)=0)
    (py : ∀ t∈W, ∀ w, fderiv ℝ Y t w + actualReferenceCoverCoefficients S hS p₂ (boxTotal P.base t) (fderiv ℝ (boxTotal P.base) t w) (Y t)=0) :
    ∀ y∈W, ∀ z∈W, inner ℝ (X y) (Y y) = inner ℝ (X z) (Y z) := by
  let G := fun t => inner ℝ (X t) (Y t)
  have zero (t) (ht : t∈W) : HasFDerivAt (𝕜:=ℝ) G 0 t := by
    have deriv := (dx t ht).hasFDerivAt.inner ℝ (dy t ht).hasFDerivAt
    convert deriv using 1
    ext v
    have sh := actualReferenceCoverCoefficients_skew S hS p₂ (boxTotal P.base t)
      (actualBox_post_at x d S p₁ p₂ P.base P.post t (P.fits t (sub ht))).2.1.1
      (fderiv ℝ (boxTotal P.base) t v) (X t) (Y t)
    simp at sh
    simp [fderivInnerCLM_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
      eq_neg_of_add_eq_zero_left (px t ht v),eq_neg_of_add_eq_zero_left (py t ht v),inner_neg_left,inner_neg_right] <;> linarith
  intro y hy z hz
  apply cw.is_const_of_fderivWithin_eq_zero (𝕜:=ℝ) (f:=G) _ _ hy hz
  · intro t ht; exact (zero t ht).differentiableAt.differentiableWithinAt
  · intro t ht; rw [fderivWithin_of_isOpen ow ht,(zero t ht).fderiv]
#print axioms two_parallel_gram_constant
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
