import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25SmoothMatchedTriple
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
local instance completeTripleNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance completeTripleNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance completeTripleOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance completeTripleOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
include hPositive D20 in
theorem original_three_chart_clutch [NeZero n] (p₃ : Completion.Surface d.disk) (a b c : axisPlane)
    (ha : a.val∈actualStrictTail S p₁) (hb : b.val∈actualStrictTail S p₂) (hc : c.val∈actualStrictTail S p₃)
    (ab : F₁ a.val=F₂ b.val) (bc : F₂ b.val=uniformizingMap S.completion n (S.atlas.charts p₃).chart c.val)
    (out : F₁ a.val∈actualEndOpen S.completion true) :
    ∃ (P : PhysicalOutgoingWindow x d S p₁ p₂ hS hAb anchor a)
      (Q : PhysicalOutgoingWindow x d S p₂ p₃ hS hAb anchor b)
      (R : PhysicalOutgoingWindow x d S p₁ p₃ hS hAb anchor a),
      ∀ y∈R.W, y∈P.W ∧ boxTotal P.base y∈Q.W ∧
        boxTotal R.base y=boxTotal Q.base (boxTotal P.base y) ∧ R.J y=(Q.J (boxTotal P.base y)).comp (P.J y) := by
  obtain ⟨P⟩ := actual_outgoing_window x d S p₁ p₂ hS hAb hPositive anchor D20 b ha hb ab out
  obtain ⟨Q⟩ := actual_outgoing_window x d S p₂ p₃ hS hAb hPositive anchor D20 c hb hc bc (ab ▸ out)
  obtain ⟨R,law⟩ := compose_outgoing_native_windows x d S p₁ p₂ hS hAb hPositive anchor D20 p₃ a b hb ab P Q
  exact ⟨P,Q,R,law⟩
#print axioms original_three_chart_clutch
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
