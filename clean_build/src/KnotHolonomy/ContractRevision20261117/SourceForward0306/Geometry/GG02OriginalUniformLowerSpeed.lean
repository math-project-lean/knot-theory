import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02BothSignedCanonicalApproaches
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


theorem originalUniformLowerSpeed (hS : S.GeometryConditions) (p : Completion.Surface d.disk)
    (c : Model 4) (r : ℝ) : ∃k : ℝ,0<k ∧
      ∀z∈Metric.closedBall c r,∀v : Model 4,k*‖v‖ ≤ coordinateMetricSpeed (m(p)) (z,v) := by
  let K := Metric.closedBall c r ×ˢ Metric.sphere (0 : Model 4) 1
  have cp : IsCompact K := (isCompact_closedBall c r).prod (isCompact_sphere _ _)
  have cm := (actualCoverMetricTensor_contDiff n (S.metricData.surfaceMetrics p)
    (S.metricData.normalConnections p) (hS.metric.2.1.2.1 p)).continuous
  have cs : Continuous (coordinateMetricSpeed (m(p))) := Real.continuous_sqrt.comp
    (((cm.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd)
  by_cases ne : K.Nonempty
  · obtain ⟨a,ha,minim⟩ := cp.exists_isMinOn ne cs.continuousOn
    have unit : ‖a.2‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using ha.2
    have ap := coordinateMetricSpeed_positive (m(p)) a.1 a.2 (actualCoverMetricTensor_positive n _ _ a.1 a.2
      (fun h=>by simp [h] at unit))
    refine ⟨_,ap,?_⟩
    intro z hz v
    by_cases zero : v=0
    · simp [zero,coordinateMetricSpeed]
    have pos := norm_pos_iff.mpr zero
    let u := ‖v‖⁻¹ • v
    have normu : ‖u‖=1 := by simp [u,norm_smul,Real.norm_eq_abs,abs_of_pos pos,inv_mul_cancel₀ pos.ne']
    have mem : (z,u)∈K := ⟨hz,by simpa [Metric.mem_sphere,dist_zero_right] using normu⟩
    have le := minim mem
    have decomp : ‖v‖ • u=v := by simp [u,smul_smul,pos.ne']
    calc _ ≤ coordinateMetricSpeed (m(p)) (z,u)*‖v‖ := mul_le_mul_of_nonneg_right le pos.le
         _ = coordinateMetricSpeed (m(p)) (z,‖v‖ • u) := by
           simp only [coordinateMetricSpeed,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
           rw [←mul_assoc,←sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq pos.le,mul_comm]
         _ = _ := by rw [decomp]
  · refine ⟨1,zero_lt_one,?_⟩
    intro z hz v
    by_cases h : v=0
    · simp [h,coordinateMetricSpeed]
    have pos := norm_pos_iff.mpr h
    apply False.elim; apply ne
    refine ⟨(z,‖v‖⁻¹ • v),hz,?_⟩
    simp [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos pos,inv_mul_cancel₀ pos.ne']
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.originalUniformLowerSpeed
