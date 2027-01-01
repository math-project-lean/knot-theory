import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02LengthInfimum
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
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

set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)

theorem originalActualFixedEnds (hS : S.GeometryConditions) (p : Completion.Surface d.disk)
    {c y z : Model 4} {r : ℝ} (γ : ActualPiecewiseCurve c r y z)
    (hy : normalProjection y≠0) (hz : normalProjection z≠0) :
    (∃ ws : ℕ → List (Model 4),(∀ j,PuncturedPolygon c r y (ws j) z) ∧
      Tendsto (fun j=>polygonMetricLength (m(p)) y (ws j) z) atTop (𝓝 (γ.length (m(p))))) ∧
    sInf (fullCosts c y z r (m(p)))=sInf (puncturedPolygonCosts c y z r (m(p))) := by
  have cm := (actualCoverMetricTensor_contDiff n (S.metricData.surfaceMetrics p)
    (S.metricData.normalConnections p) (hS.metric.2.1.2.1 p)).continuous
  have cg : Continuous (fun v : Model 4 × Model 4=>(m(p)) v.1 v.2 v.2) :=
    (((cm.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd)
  have step (j : ℕ) := γ.punctured_polygon_approx (m(p)) cg.continuousOn hy hz
    (1/((j:ℝ)+1)) (by positivity)
  choose ws hp hd using step
  refine ⟨⟨ws,hp,?_⟩,actual_length_infimum_eq (m(p)) cg.continuousOn hy hz⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  refine ⟨N,fun j hj=>?_⟩
  have hnreal : (N:ℝ)≤(j:ℝ) := by exact_mod_cast hj
  have he : 1<(N:ℝ)*ε := (div_lt_iff₀ hε).mp hN
  exact (hd j).trans ((div_lt_iff₀ (show (0:ℝ)<(j:ℝ)+1 by positivity)).mpr (by nlinarith))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.originalActualFixedEnds
