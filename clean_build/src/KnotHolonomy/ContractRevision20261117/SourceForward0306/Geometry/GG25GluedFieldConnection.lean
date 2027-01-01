import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25WholeOutgoingOverlapField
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
local instance gluedConnectionNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance gluedConnectionNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
theorem gaugeAlong_same_postings (u v u' v' : Model 4 → Model 4)
    (a₁ : PairedPosting x d S p₁ p₂ u v) (a₂ : PairedPosting x d S p₁ p₂ u' v')
    (y : Model 4) (hu : u y=u' y) (hv : v y=v' y) :
    gaugeAlong x d S p₁ p₂ u v a₁ y = gaugeAlong x d S p₁ p₂ u' v' a₂ y := by
  unfold gaugeAlong
  congr 1 <;> apply Subtype.ext <;> assumption
include hS hAb hPositive D20 post in
theorem actual_glued_original_connection (t₀ : Model 4) (h₀ : t₀∈U) :
    ∃ (O : Set (Model 4)) (J : Model 4 → ActualModelEnd), IsOpen O ∧
      (∀ c, boxFits a r c → F₁ c ∈ actualEndOpen S.completion true → c∈O) ∧
      ContinuousOn J O ∧
      (∀ t∈O, ∃ E : AdjointModel ≃ₗᵢ[ℝ] AdjointModel, (∀ l, E l=J t l) ∧
        ∀ i j, E (GG16.actualModelBracket i j)=GG16.actualModelBracket (E i) (E j)) ∧
      ∀ t∈U, ∀ w l,
      fderiv ℝ (fun y=>J y l) t w +
        actualReferenceCoverCoefficients S hS p₂ (boxTotal f t) (fderiv ℝ (boxTotal f) t w) (J t l) =
        J t (actualReferenceCoverCoefficients S hS p₁ t w l) := by
  obtain ⟨u,v,dat,uv,O,J,oo,inside,cont,reg,frame⟩ := actual_outgoing_glued_field x d S p₁ p₂ hS hAb hPositive anchor D20 f post t₀ h₀
  obtain ⟨g,h,p,conn⟩ := originalOutgoingConnectionOnFilledLift x d S p₁ p₂ hS hAb hPositive anchor D20 f post t₀ h₀
  have agree (y) (hy : y∈U) (l : AdjointModel) : J y l = gaugeAlong x d S p₁ p₂ g h p y l := by
    have eq := gaugeAlong_same_postings x d S p₁ p₂ u v g h dat p y
      ((uv y hy).1.trans (conn y hy).1.eq_of_nhds.symm)
      ((uv y hy).2.trans (conn y hy).2.1.eq_of_nhds.symm)
    exact (reg y (inside y hy.1 hy.2.2) hy.2.1 l).trans (congrArg (fun E : AdjointModel ≃ₗᵢ[ℝ] AdjointModel => E l) eq)
  refine ⟨O,J,oo,inside,cont,frame,?_⟩
  intro t ht w l
  have germ : (fun y => J y l) =ᶠ[𝓝 t] (fun y => gaugeAlong x d S p₁ p₂ g h p y l) :=
    Filter.eventuallyEq_of_mem ((outgoingPuncture_open x d S p₁ p₂ f post).mem_nhds ht) (fun y hy => agree y hy l)
  rw [germ.fderiv_eq,agree t ht l,agree t ht]
  exact (conn t ht).2.2 w l
#print axioms actual_glued_original_connection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
