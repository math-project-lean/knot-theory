import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualSeedComponent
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
local instance indepPhysGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance indepPhysGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance indepPhysGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance indepPhysGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open GG13StrictEndLocation
variable {p : Completion.Surface d.disk}
include hPositive D20 in
theorem independent_original_seeds_glue [NeZero n] (P : PhysicalOutgoingWindow x d S p₁ p₂ hS hAb anchor a)
    (A : OriginalColumnSeed x d S hS hAb p₁) (B : OriginalColumnSeed x d S hS hAb p₂)
    (z : Model 4) (r : ℝ) (sub : ∀ q∈Metric.ball z r, q∈P.W ∧ q∈seedBox x d S hS hAb A ∧ boxTotal P.base q∈seedBox x d S hS hAb B)
    (t : Model 4) (ht : t∈Metric.ball z r) (ta : t∈seedComponent x d S hS hAb A)
    (tb : boxTotal P.base t∈seedComponent x d S hS hAb B) :
    let Ac := moveSeed x d S hS hAb A t (sub _ ht).2.1
    let Bc := moveSeed x d S hS hAb B (boxTotal P.base t) (sub _ ht).2.2
    ∃ k : ℕ,k<n ∧ (actualOutgoingPositiveDeck x d S.completion n)^[k] (seedLift x d S hS hAb Ac)=seedLift x d S hS hAb Bc ∧
      ∀ y∈Metric.ball z r, ∀ v, P.J y (originalCol x d S hS hAb anchor A v y)=
        originalCol x d S hS hAb anchor B (rho S hS hAb anchor (k:ZMod n) v) (boxTotal P.base y) := by
  let Ac := moveSeed x d S hS hAb A t (sub _ ht).2.1
  let Bc := moveSeed x d S hS hAb B (boxTotal P.base t) (sub _ ht).2.2
  have ta' := (seed_component_in x d S hS hAb A ta).1.1.1
  have tb' := (seed_component_in x d S hS hAb B tb).1.1.1
  obtain ⟨k,kn,kp,m⟩ := full_signed_frame_equality x d S p₁ p₂ hS hAb hPositive anchor D20 P Ac Bc z r sub ta' tb' ht (fun h => (A.off ta').2 ((actualUniformizingMap_surface_iff S.completion n C₁ t (A.off ta').1).mpr h)) rfl
  refine ⟨k,kn,kp,?_⟩; intro y hy v
  rw [full_frame_independent_of_seed_on_component x d S hS hAb hPositive anchor D20 A t ta y (sub _ hy).2.1 v,
    full_frame_independent_of_seed_on_component x d S hS hAb hPositive anchor D20 B _ tb _ (sub _ hy).2.2]
  exact m y hy v
#print axioms independent_original_seeds_glue
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
