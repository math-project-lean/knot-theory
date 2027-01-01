import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02OriginalUniformLowerSpeed
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25FilledConnectionGauge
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

include post hS in
theorem actual_lift_uniform_derivative (c : Model 4) (hc : boxFits a r c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝 c, t ∈ U → ∀ w : Model 4, ‖w‖ ≤ 1 →
      ‖fderiv ℝ (boxTotal f) t w‖ ≤ K := by
  let g := boxTotal f
  let A := Metric.closedBall c 1 ×ˢ Metric.closedBall (0 : Model 4) 1
  have cp : IsCompact A := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have ne : A.Nonempty := ⟨(c,0),Metric.mem_closedBall_self zero_le_one,Metric.mem_closedBall_self zero_le_one⟩
  have cm := (actualCoverMetricTensor_contDiff n (S.metricData.surfaceMetrics p₁) (S.metricData.normalConnections p₁) (hS.metric.2.1.2.1 p₁)).continuous
  have cs : Continuous (GG02.coordinateMetricSpeed (m(p₁))) := Real.continuous_sqrt.comp (((cm.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd)
  obtain ⟨b,_,upper⟩ := cp.exists_isMaxOn ne cs.continuousOn
  obtain ⟨k,hk,lower⟩ := GG02.originalUniformLowerSpeed x d S hS p₂ (g c) 1
  refine ⟨GG02.coordinateMetricSpeed (m(p₁)) b/k,div_nonneg (Real.sqrt_nonneg _) hk.le,?_⟩
  have cg := boxTotal_contAt f c hc
  filter_upwards [Metric.ball_mem_nhds c zero_lt_one,cg.preimage_mem_nhds (Metric.ball_mem_nhds (g c) zero_lt_one)] with t st gt
  intro ht w hw
  have lo := lower (g t) (Metric.ball_subset_closedBall gt) (fderiv ℝ g t w)
  have eq := original_box_metric_isometry x d S p₁ p₂ hS f post t ht.1 ht.2.1 w w
  have es : GG02.coordinateMetricSpeed (m(p₂)) (g t,fderiv ℝ g t w) = GG02.coordinateMetricSpeed (m(p₁)) (t,w) := congrArg Real.sqrt eq
  rw [es] at lo
  have up := upper (show (t,w)∈A from ⟨Metric.ball_subset_closedBall st,by simpa using hw⟩)
  exact (le_div_iff₀ hk).mpr (by simpa [mul_comm] using lo.trans up)
#print axioms actual_lift_uniform_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
