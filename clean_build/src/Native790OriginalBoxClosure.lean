import Native790ActualJoined
import Native790AxisReadback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.Native782
open GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG24 GG01 GG13CoverNative
universe u


open GG13 GG06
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
open GG02 Manifold
theorem native790_original_joined_twoSided (hS : S.GeometryConditions) (p : Completion.Surface d.disk)
    (U : Set (Model 4)) (hU : IsOpen U) (a b : Model 4)
    (ha : normalProjection a≠0) (hb : normalProjection b≠0)
    {l : ℝ} (path : ambientPathLength 𝓘(ℝ,Model 4) (m(p)) U a b l)
    (ε : ℝ) (hε : 0<ε) :
    ∃ j,ambientPathLength 𝓘(ℝ,Model 4) (m(p)) (U∩{z|normalProjection z≠0}) a b j ∧ |j-l|<ε := by
  have ap := native790_actual_joined_twoSided (m(p)) (native782_quadratic_continuous x d S hS p)
    native790ActualF U hU a b ((native790_original_axis a).mpr ha) ((native790_original_axis b).mpr hb) path ε hε
  simpa only [native790_original_axis,Set.ofPred_and,Set.ofPred_mem_eq] using ap
 theorem native790_original_intrinsic_eq (hS : S.GeometryConditions) (p : Completion.Surface d.disk)
    (U : Set (Model 4)) (hU : IsOpen U) (a b : Model 4)
    (ha : normalProjection a≠0) (hb : normalProjection b≠0) :
    ambientIntrinsic 𝓘(ℝ,Model 4) (m(p)) (U∩{z|normalProjection z≠0}) a b =
    ambientIntrinsic 𝓘(ℝ,Model 4) (m(p)) U a b := by
  apply truePathInfimum_eq_of_endpointApprox 𝓘(ℝ,Model 4) (m(p)) _ U inter_subset_left a b
  intro l path ε he
  obtain ⟨j,hj,bd⟩ := native790_original_joined_twoSided x d S hS p U hU a b ha hb path ε he
  exact ⟨j,hj,by linarith [(abs_lt.mp bd).2]⟩
 theorem native790_actual_box_intrinsic_eq (hS : S.GeometryConditions) (p : Completion.Surface d.disk)
    (a : axisPlane) (r : ℝ) (u v : Model 4)
    (hu : normalProjection u≠0) (hv : normalProjection v≠0) :
    ambientIntrinsic 𝓘(ℝ,Model 4) (m(p)) (range (actual782BoxPosition a r)∩{z|normalProjection z≠0}) u v =
    ambientIntrinsic 𝓘(ℝ,Model 4) (m(p)) (range (actual782BoxPosition a r)) u v :=
  native790_original_intrinsic_eq x d S hS p _ (actual782Box_open a r) u v hu hv
 theorem native790_actual_box_sequence (hS : S.GeometryConditions) (p : Completion.Surface d.disk)
    (a : axisPlane) (r : ℝ) (u v : Model 4)
    (hu : normalProjection u≠0) (hv : normalProjection v≠0)
    {l : ℝ} (path : ambientPathLength 𝓘(ℝ,Model 4) (m(p)) (range (actual782BoxPosition a r)) u v l) :
    ∃ J : ℕ → ℝ,
      (∀ k,ambientPathLength 𝓘(ℝ,Model 4) (m(p)) (range (actual782BoxPosition a r)∩{z|normalProjection z≠0}) u v (J k)) ∧
      Tendsto J atTop (𝓝 l) := by
  have ap (k:ℕ) := native790_original_joined_twoSided x d S hS p _ (actual782Box_open a r) u v hu hv path
    ((1:ℝ)/(k+1)) (by positivity)
  choose J hp hd using ap
  refine ⟨J,hp,?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hbound : ∀ k,dist (J k) l ≤ (1:ℝ)/(k+1) := fun k=>by simpa only [Real.dist_eq] using (hd k).le
  exact squeeze_zero (fun _=>dist_nonneg) hbound tendsto_one_div_add_atTop_nhds_zero_nat
#print axioms native790_original_joined_twoSided
#print axioms native790_actual_box_intrinsic_eq
#print axioms native790_actual_box_sequence
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.Native782
