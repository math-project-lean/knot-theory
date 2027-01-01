import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25LieGaugeOnWholeBall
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
local instance actualAutomorphismNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance actualAutomorphismNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
open GG16
include hS hAb hPositive D20 post in
theorem original_outgoing_axial_lie_automorphism (t₀ : Model 4) (h₀ : t₀∈U) :
    ∃ (u v : Model 4 → Model 4) (dat : PairedPosting x d S p₁ p₂ u v),
    (∀ t ∈ U, u t = t ∧ v t = boxTotal f t) ∧
    ∀ c : Model 4, boxFits a r c → F₁ c ∈ actualEndOpen S.completion true →
      ∃ R : ℝ, 0<R ∧ ∃ (A : C(Model 4,ActualModelEnd)) (L : NNReal),
      LipschitzWith L A ∧
      (∀ t∈Metric.ball c R, normalProjection t ≠ 0 → ∀ l, A t l = gaugeAlong x d S p₁ p₂ u v dat t l) ∧
      ∀ t∈Metric.ball c R, ∃ E : AdjointModel ≃ₗᵢ[ℝ] AdjointModel,
        (∀ l, E l=A t l) ∧ (∀ i j, E (actualModelBracket i j)=actualModelBracket (E i) (E j)) ∧
        ∀ i j k, (1/2:ℝ)*inner ℝ (actualModelBracket (E i) (E j)) (E k) =
          (1/2:ℝ)*inner ℝ (actualModelBracket i j) k := by
  obtain ⟨u,v,dat,uv,all⟩ := actual_outgoing_axial_operator x d S p₁ p₂ hS hAb hPositive anchor D20 f post t₀ h₀
  refine ⟨u,v,dat,uv,?_⟩; intro c hc he
  obtain ⟨R,hR,A,L,lip,reg,iso,_⟩ := all c hc he
  refine ⟨R,hR,A,L,lip,reg,?_⟩; intro t ht
  let E := axialLieIso (A t) (iso t ht)
  have br (i j) : E (actualModelBracket i j) = actualModelBracket (E i) (E j) :=
    axialGauge_bracket x d S p₁ p₂ u v dat c R A reg ht i j
  refine ⟨E,fun _ => rfl,br,?_⟩; intro i j k; rw [←br,E.inner_map_map]
#print axioms original_outgoing_axial_lie_automorphism
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
