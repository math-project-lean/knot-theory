import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25NativeFullAxisColumnDerivative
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
local instance signedSmoothNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance signedSmoothNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance signedOneSmoothNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance signedOneSmoothNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
include hPositive D20 post in
theorem replace_posting_by_signed [NeZero n] (W : Set (Model 4)) (ow : IsOpen W) (nw : W.Nonempty)
  (fits : ∀ y∈W, boxFits a r y) (endW : ∀ y∈W, F₁ y∈actualEndOpen S.completion true)
  (u v : Model 4→Model 4) (dat : PairedPosting x d S p₁ p₂ u v) (J : Model 4 → ActualModelEnd)
  (read : ∀ y∈W, normalProjection y ≠ 0 → u y=y ∧ v y=boxTotal f y ∧ ∀ l, J y l=gaugeAlong x d S p₁ p₂ u v dat y l) :
  ∃ (g h : Model 4→Model 4) (p : PairedPosting x d S p₁ p₂ g h),
    ∀ y∈W, normalProjection y ≠ 0 →
      g y=y ∧ h y=boxTotal f y ∧ (∀ l, J y l=gaugeAlong x d S p₁ p₂ g h p y l) ∧
      reciprocalSignedAt x d S p₁ p₂ hS hAb anchor g h p y := by
  obtain ⟨t₀,wt,nt⟩ := actualNormalComplement_dense.inter_open_nonempty W ow nw
  have ht (y) (hy : y∈W) (ny : normalProjection y ≠ 0) : y∈U := ⟨fits y hy,ny,endW y hy⟩
  obtain ⟨g,h,p,laws⟩ := originalOutgoingGaugeOnFilledLift x d S p₁ p₂ hS hAb hPositive anchor D20 f post t₀ (ht t₀ wt nt)
  refine ⟨g,h,p,?_⟩; intro y hy ny
  obtain ⟨gg,hh,_,sg⟩ := laws y (ht y hy ny)
  obtain ⟨uu,vv,rr⟩ := read y hy ny
  have eq := gaugeAlong_same_postings x d S p₁ p₂ u v g h dat p y (uu.trans gg.eq_of_nhds.symm) (vv.trans hh.eq_of_nhds.symm)
  exact ⟨gg.eq_of_nhds,hh.eq_of_nhds,fun l => (rr l).trans (congrArg (fun E : AdjointModel ≃ₗᵢ[ℝ] AdjointModel => E l) eq),sg⟩
#print axioms replace_posting_by_signed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
