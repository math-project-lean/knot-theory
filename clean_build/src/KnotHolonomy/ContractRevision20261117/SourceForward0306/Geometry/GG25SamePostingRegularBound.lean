import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25NativePuncturedLiftBound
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


local instance actualEndNormedGroup : NormedAddCommGroup ActualModelEnd :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance actualEndNormedSpace : NormedSpace ℝ ActualModelEnd :=
  ContinuousLinearMap.toNormedSpace
local instance actualOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance actualOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
include hS hAb hPositive D20 post in
theorem actual_bound_on_posted_smooth_gauge (t₀ : Model 4) (h₀ : t₀ ∈ U) :
    ∃ (u v : Model 4 → Model 4) (dat : PairedPosting x d S p₁ p₂ u v),
    (∀ t ∈ U, u t = t ∧ v t = boxTotal f t ∧ ∀ l : AdjointModel,
      DifferentiableAt ℝ (fun y => gaugeAlong x d S p₁ p₂ u v dat y l) t) ∧
    ∀ c : Model 4, boxFits a r c → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝 c, t ∈ U →
      ∀ w : Model 4, ‖w‖ ≤ 1 → ∀ l : AdjointModel, ‖l‖ ≤ 1 →
      ‖fderiv ℝ (fun y => gaugeAlong x d S p₁ p₂ u v dat y l) t w‖ ≤ K := by
  obtain ⟨u,v,dat,ge⟩ := originalOutgoingConnectionOnFilledLift x d S p₁ p₂ hS hAb hPositive anchor D20 f post t₀ h₀
  refine ⟨u,v,dat,?_,?_⟩
  · intro t ht
    have e := ge t ht
    refine ⟨e.1.eq_of_nhds,e.2.1.eq_of_nhds,?_⟩
    intro l
    have h := actualOutgoing_gauge_jointSmooth x d S p₁ p₂ hS hAb hPositive anchor D20 u v dat t l
      (contDiffAt_id.congr_of_eventuallyEq e.1)
      ((actualBoxLift_punctured_smooth x d S p₁ p₂ hS.metric.1 f post t ht.1 ht.2.1).congr_of_eventuallyEq e.2.1)
    exact (h.comp t (contDiffAt_id.prodMk (contDiffAt_const (c:=l)))).differentiableAt (by simp)
  intro c hc
  let g := boxTotal f
  let A := actualReferenceCoverCoefficients S hS p₁
  let B := actualReferenceCoverCoefficients S hS p₂
  have postc := actualBox_post_at x d S p₁ p₂ f post c hc
  have ca := ((actualReferenceCoverCoefficients_smooth S hS p₁).continuousOn.continuousAt
    ((uniformizingSource_isOpen S.completion n C₁).mem_nhds postc.1.1))
  have cb := ((actualReferenceCoverCoefficients_smooth S hS p₂).continuousOn.continuousAt
    ((uniformizingSource_isOpen S.completion n C₂).mem_nhds postc.2.1.1)).comp (boxTotal_contAt f c hc)
  obtain ⟨Q,hQ,bd⟩ := actual_lift_uniform_derivative x d S p₁ p₂ hS f post c hc
  let a₁ := ‖A c‖ + 1
  let a₂ := ‖B (g c)‖ + 1
  have h1 : 0 ≤ a₁ := add_nonneg (norm_nonneg _) zero_le_one
  have h2 : 0 ≤ a₂ := add_nonneg (norm_nonneg _) zero_le_one
  refine ⟨a₁ + a₂*Q,add_nonneg h1 (mul_nonneg h2 hQ),?_⟩
  have ea : ∀ᶠ t in 𝓝 c, ‖A t‖ < a₁ := ca.norm.eventually (gt_mem_nhds (lt_add_one ‖A c‖))
  have eb : ∀ᶠ t in 𝓝 c, ‖B (g t)‖ < a₂ := cb.norm.eventually (gt_mem_nhds (lt_add_one ‖B (g c)‖))
  filter_upwards [bd,ea,eb] with t ht ha hb
  intro htU w hw l hl
  let J := gaugeAlong x d S p₁ p₂ u v dat t
  let dw := fderiv ℝ g t w
  have e := (ge t htU).2.2 w l
  have E := eq_sub_of_add_eq e
  rw [E]
  have source : ‖A t w l‖ ≤ a₁ := calc
    _ ≤ ‖A t w‖ * ‖l‖ := (A t w).le_opNorm _
    _ ≤ ‖A t w‖ := mul_le_of_le_one_right (norm_nonneg _) hl
    _ ≤ ‖A t‖ * ‖w‖ := (A t).le_opNorm _
    _ ≤ ‖A t‖ := mul_le_of_le_one_right (norm_nonneg _) hw
    _ ≤ _ := ha.le
  have out : ‖B (g t) dw (J l)‖ ≤ a₂*Q := calc
    _ ≤ ‖B (g t) dw‖ * ‖J l‖ := (B (g t) dw).le_opNorm _
    _ ≤ ‖B (g t) dw‖ := mul_le_of_le_one_right (norm_nonneg _) ((J.norm_map l).le.trans hl)
    _ ≤ ‖B (g t)‖ * ‖dw‖ := (B (g t)).le_opNorm _
    _ ≤ _ := mul_le_mul hb.le (ht htU w hw) (norm_nonneg _) h2
  exact (norm_sub_le _ _).trans (add_le_add ((J.norm_map (A t w l)).le.trans source) out)
#print axioms actual_bound_on_posted_smooth_gauge
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
