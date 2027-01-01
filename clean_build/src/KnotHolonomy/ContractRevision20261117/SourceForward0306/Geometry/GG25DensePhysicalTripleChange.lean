import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25GluedSignedPostingReadback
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
local instance cocycleNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance cocycleNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance cocycleOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance cocycleOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
theorem original_allpoint_cocycle_on_matched_triple (p₃ : Completion.Surface d.disk)
    (W : Set (Model 4)) (ow : IsOpen W) (A B C : Model 4 → ActualModelEnd)
    (aC : ContinuousOn A W) (bC : ContinuousOn B W) (cC : ContinuousOn C W)
    (physical : ∀ t∈W, normalProjection t ≠ 0 →
      ∃ (z : OffAxisSource (G:=S.completion) n C₁) (w : OffAxisSource (G:=S.completion) n C₂)
        (v : OffAxisSource (G:=S.completion) n (S.atlas.charts p₃).chart)
        (h : coverPoint n C₁ z=coverPoint n C₂ w) (k : coverPoint n C₂ w=coverPoint n (S.atlas.charts p₃).chart v),
        (∀ l, A t l = nativePhysicalChange x d S p₁ p₂ z w h l) ∧
        (∀ l, B t l = nativePhysicalChange x d S p₂ p₃ w v k l) ∧
        (∀ l, C t l = nativePhysicalChange x d S p₁ p₃ z v (h.trans k) l)) :
    ∀ t∈W, (B t).comp (A t)=C t := by
  let T := W ∩ {t : Model 4 | normalProjection t ≠ 0}
  have den : W ⊆ closure T := actualNormalComplement_dense.open_subset_closure_inter ow
  have eq (t) (ht : t∈T) : (B t).comp (A t)=C t := by
    obtain ⟨z,w,v,h,k,ar,br,cr⟩ := physical t ht.1 ht.2
    apply ContinuousLinearMap.ext; intro l
    change B t (A t l) = C t l
    rw [ar,br,cr]
    exact congrArg (fun E : AdjointModel ≃ₗᵢ[ℝ] AdjointModel => E l)
      (nativePhysicalChange_cocycle x d S p₁ p₂ p₃ z w v h k)
  intro t ht
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (den ht)
  exact tendsto_nhds_unique_of_eventuallyEq
    (((bC.clm_comp aC).continuousAt (ow.mem_nhds ht)).continuousWithinAt (s:=T))
    ((cC.continuousAt (ow.mem_nhds ht)).continuousWithinAt (s:=T))
    (eventually_nhdsWithin_of_forall eq)
#print axioms original_allpoint_cocycle_on_matched_triple
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
