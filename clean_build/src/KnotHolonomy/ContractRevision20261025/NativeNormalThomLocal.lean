import KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
noncomputable section
set_option autoImplicit false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
namespace KnotHolonomy.ContractRevision20261025.NativeNormalThomLocal
open NativeNormalAngularCartan NativeNormalCurvatureTensor

def angularCovector (z : Model 4) : Model 4 →L[ℝ] ℝ :=
  ((z 2)^2 + (z 3)^2)⁻¹ •
    (z 2 • coordinateProjection 3 - z 3 • coordinateProjection 2)

def radialCovector (z : Model 4) : Model 4 →L[ℝ] ℝ :=
  (normalRadius z)⁻¹ •
    (z 2 • coordinateProjection 2 + z 3 • coordinateProjection 3)

def connectionCovector (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) : Model 4 →L[ℝ] ℝ :=
  (a (baseCoordinates z)).comp baseProjection

def wedgeBilinear (f g : Model 4 →L[ℝ] ℝ) : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ :=
  f.smulRight g - g.smulRight f

theorem angularCovector_apply (z w : Model 4) : angularCovector z w = angularCoefficient z w := by
  change ((z 2)^2 + (z 3)^2)⁻¹ * (z 2 * w 3 - z 3 * w 2) =
    (z 2 * w 3 - z 3 * w 2) / ((z 2)^2 + (z 3)^2)
  rw [div_eq_mul_inv, mul_comm]

theorem radialCovector_apply (z w : Model 4) : radialCovector z w = radialCoefficient z w := by
  change (normalRadius z)⁻¹ * (z 2 * w 2 + z 3 * w 3) =
    (z 2 * w 2 + z 3 * w 3) / normalRadius z
  rw [div_eq_mul_inv, mul_comm]

theorem connectionCovector_apply (a : Model 2 → Model 2 →L[ℝ] ℝ) (z w : Model 4) :
    connectionCovector a z w = a (baseCoordinates z) (baseCoordinates w) := rfl

theorem wedgeBilinear_apply (f g : Model 4 →L[ℝ] ℝ) (u v : Model 4) :
    wedgeBilinear f g u v = f u * g v - g u * f v := rfl

def connectionCurvatureBilinear (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ :=
  pullbackBilinear (normalCurvatureBilinear a (baseCoordinates z)) baseProjection

theorem connectionCurvatureBilinear_apply (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z u v : Model 4) :
    connectionCurvatureBilinear a z u v =
      localNormalCurvature a (baseCoordinates z) (baseCoordinates u) (baseCoordinates v) := rfl

/-- The full original cutoff derivative, with its positive Cartan connection
term, multiplied by the original negative Thom normalization. -/
def localThomBilinear (chi : ℝ → ℝ) (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ :=
  (-(2 * Real.pi)⁻¹) •
    (chi (normalRadius z) • connectionCurvatureBilinear a z +
      deriv chi (normalRadius z) •
        wedgeBilinear (radialCovector z) (angularCovector z + connectionCovector a z))

def localThomForm (chi : ℝ → ℝ) (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) ℝ :=
  bilinearTwoForm (localThomBilinear chi a z)

theorem localThomBilinear_apply (chi : ℝ → ℝ) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z u v : Model 4) :
    localThomBilinear chi a z u v =
      -(chi (normalRadius z) * localNormalCurvature a (baseCoordinates z)
          (baseCoordinates u) (baseCoordinates v) +
        deriv chi (normalRadius z) *
          (radialCoefficient z u * (angularCoefficient z v + a (baseCoordinates z) (baseCoordinates v)) -
            radialCoefficient z v * (angularCoefficient z u + a (baseCoordinates z) (baseCoordinates u)))) /
        (2 * Real.pi) := by
  simp only [localThomBilinear, add_apply, smul_apply, smul_eq_mul,
    connectionCurvatureBilinear_apply, wedgeBilinear_apply, radialCovector_apply,
    angularCovector_apply, connectionCovector_apply]
  rw [div_eq_mul_inv]
  ring

theorem localThomForm_apply (chi : ℝ → ℝ) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z : Model 4) (v : Fin 2 → Model 4) :
    localThomForm chi a z v = localThomBilinear chi a z (v 0) (v 1) := rfl

theorem wedgeBilinear_zero_left (g : Model 4 →L[ℝ] ℝ) : wedgeBilinear 0 g = 0 := by
  ext u v
  change 0 * g v - g u * 0 = 0
  ring

theorem normalRadius_eq_zero (z : Model 4) (hz : z 2 = 0 ∧ z 3 = 0) : normalRadius z = 0 := by
  change Real.sqrt ((z 2)^2 + (z 3)^2) = 0
  rw [hz.1,hz.2]
  norm_num

/-- The complete tensor, including its axis value, equals the same connection
curvature near the axis. The apparently singular cutoff term vanishes there. -/
theorem localThomBilinear_small (chi : ℝ → ℝ) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (R : ℝ) (hcut : ∀ x : ℝ, 0 ≤ x → x ≤ R → chi x = 1)
    (z : Model 4) (hr : normalRadius z < R) :
    localThomBilinear chi a z = (-(2 * Real.pi)⁻¹) • connectionCurvatureBilinear a z := by
  have hnon : 0 ≤ normalRadius z := Real.sqrt_nonneg _
  ext u v
  rw [localThomBilinear_apply]
  change _ = -(2 * Real.pi)⁻¹ *
    localNormalCurvature a (baseCoordinates z) (baseCoordinates u) (baseCoordinates v)
  rw [hcut (normalRadius z) hnon hr.le]
  by_cases hz : z 2 = 0 ∧ z 3 = 0
  · have hrad (w : Model 4) : radialCoefficient z w = 0 := by
      change (z 2 * w 2 + z 3 * w 3) / normalRadius z = 0
      rw [hz.1,hz.2]
      simp only [zero_mul,zero_add,zero_div]
    rw [hrad u,hrad v]
    ring
  · rw [cutoff_deriv_zero chi R (normalRadius z) hcut (normal_radius_pos z hz) hr]
    ring

theorem localThomBilinear_swap (chi : ℝ → ℝ) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z u v : Model 4) :
    localThomBilinear chi a z u v = -localThomBilinear chi a z v u := by
  rw [localThomBilinear_apply,localThomBilinear_apply]
  have hc : localNormalCurvature a (baseCoordinates z) (baseCoordinates u) (baseCoordinates v) =
      -localNormalCurvature a (baseCoordinates z) (baseCoordinates v) (baseCoordinates u) :=
    normalCurvatureBilinear_swap a (baseCoordinates z) (baseCoordinates v) (baseCoordinates u)
  rw [hc]
  ring

theorem normalRadius_smoothAt (z : Model 4) (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    ContDiffAt ℝ ∞ normalRadius z := by
  exact ((coordinateProjection 2).contDiff.contDiffAt.pow 2 |>.add
    ((coordinateProjection 3).contDiff.contDiffAt.pow 2)).sqrt (normal_square_ne_zero z hz)

theorem cutoff_derivative_smooth (chi : ℝ → ℝ) (hc : ContDiff ℝ ∞ chi) :
    ContDiff ℝ ∞ (deriv chi) := by
  exact (hc.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem angular_evaluation_smoothAt (V : Model 4 → Model 4) (z : Model 4)
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) (hV : ContDiffAt ℝ ∞ V z) :
    ContDiffAt ℝ ∞ (fun y => angularCoefficient y (V y)) z := by
  have h2 := (coordinateProjection 2).contDiff.contDiffAt (n := ∞) (x := z)
  have h3 := (coordinateProjection 3).contDiff.contDiffAt (n := ∞) (x := z)
  have hV2 := (coordinateProjection 2).contDiff.contDiffAt.comp z hV
  have hV3 := (coordinateProjection 3).contDiff.contDiffAt.comp z hV
  exact ((h2.mul hV3).sub (h3.mul hV2)).div
    ((h2.pow 2).add (h3.pow 2)) (normal_square_ne_zero z hz)

theorem radial_evaluation_smoothAt (V : Model 4 → Model 4) (z : Model 4)
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) (hV : ContDiffAt ℝ ∞ V z) :
    ContDiffAt ℝ ∞ (fun y => radialCoefficient y (V y)) z := by
  have h2 := (coordinateProjection 2).contDiff.contDiffAt (n := ∞) (x := z)
  have h3 := (coordinateProjection 3).contDiff.contDiffAt (n := ∞) (x := z)
  have hV2 := (coordinateProjection 2).contDiff.contDiffAt.comp z hV
  have hV3 := (coordinateProjection 3).contDiff.contDiffAt.comp z hV
  exact ((h2.mul hV2).add (h3.mul hV3)).div
    (normalRadius_smoothAt z hz) (ne_of_gt (normal_radius_pos z hz))

theorem connection_evaluation_smoothAt (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (ha : ContDiff ℝ ∞ a) (V : Model 4 → Model 4) (z : Model 4)
    (hV : ContDiffAt ℝ ∞ V z) :
    ContDiffAt ℝ ∞ (fun y => a (baseCoordinates y) (baseCoordinates (V y))) z := by
  exact (ha.contDiffAt.comp z baseProjection.contDiff.contDiffAt).clm_apply
    (baseProjection.contDiff.contDiffAt.comp z hV)

theorem curvature_evaluation_smoothAt (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (ha : ContDiff ℝ ∞ a) (U V : Model 4 → Model 4) (z : Model 4)
    (hU : ContDiffAt ℝ ∞ U z) (hV : ContDiffAt ℝ ∞ V z) :
    ContDiffAt ℝ ∞ (fun y => localNormalCurvature a (baseCoordinates y)
      (baseCoordinates (U y)) (baseCoordinates (V y))) z := by
  have hd := (ha.fderiv_right (m := ∞) (by simp)).contDiffAt.comp z
    baseProjection.contDiff.contDiffAt
  have hu := baseProjection.contDiff.contDiffAt.comp z hU
  have hv := baseProjection.contDiff.contDiffAt.comp z hV
  exact ((hd.clm_apply hu).clm_apply hv).sub ((hd.clm_apply hv).clm_apply hu)

theorem localThom_evaluation_smoothAt_off_axis (chi : ℝ → ℝ)
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (hc : ContDiff ℝ ∞ chi)
    (ha : ContDiff ℝ ∞ a) (U V : Model 4 → Model 4) (z : Model 4)
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0))
    (hU : ContDiffAt ℝ ∞ U z) (hV : ContDiffAt ℝ ∞ V z) :
    ContDiffAt ℝ ∞ (fun y => localThomBilinear chi a y (U y) (V y)) z := by
  have he : (fun y => localThomBilinear chi a y (U y) (V y)) =
      (fun y => -(chi (normalRadius y) * localNormalCurvature a (baseCoordinates y)
        (baseCoordinates (U y)) (baseCoordinates (V y)) +
        deriv chi (normalRadius y) *
          (radialCoefficient y (U y) * (angularCoefficient y (V y) +
              a (baseCoordinates y) (baseCoordinates (V y))) -
            radialCoefficient y (V y) * (angularCoefficient y (U y) +
              a (baseCoordinates y) (baseCoordinates (U y))))) / (2 * Real.pi)) :=
    funext (fun y => localThomBilinear_apply chi a y (U y) (V y))
  rw [he]
  have hr := normalRadius_smoothAt z hz
  have hcu := (angular_evaluation_smoothAt U z hz hU).add (connection_evaluation_smoothAt a ha U z hU)
  have hcv := (angular_evaluation_smoothAt V z hz hV).add (connection_evaluation_smoothAt a ha V z hV)
  have hnum := ((hc.contDiffAt.comp z hr).mul (curvature_evaluation_smoothAt a ha U V z hU hV)).add
    (((cutoff_derivative_smooth chi hc).contDiffAt.comp z hr).mul
      (((radial_evaluation_smoothAt U z hz hU).mul hcv).sub
        ((radial_evaluation_smoothAt V z hz hV).mul hcu)))
  exact hnum.neg.div_const (2 * Real.pi)

/-- Smooth extension through the actual normal axis, for arbitrary smooth
vector arguments, using the SAME cutoff's constant-one neighborhood. -/
theorem localThom_evaluation_smoothAt (chi : ℝ → ℝ)
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (hc : ContDiff ℝ ∞ chi)
    (ha : ContDiff ℝ ∞ a) (R : ℝ) (hR : 0 < R)
    (hcut : ∀ x : ℝ, 0 ≤ x → x ≤ R → chi x = 1)
    (U V : Model 4 → Model 4) (z : Model 4)
    (hU : ContDiffAt ℝ ∞ U z) (hV : ContDiffAt ℝ ∞ V z) :
    ContDiffAt ℝ ∞ (fun y => localThomBilinear chi a y (U y) (V y)) z := by
  by_cases hz : z 2 = 0 ∧ z 3 = 0
  · have hr : normalRadius z < R := by rw [normalRadius_eq_zero z hz]; exact hR
    have hcont : Continuous normalRadius := by
      change Continuous (fun y : Model 4 => Real.sqrt ((y 2)^2 + (y 3)^2))
      fun_prop
    have he : (fun y => localThomBilinear chi a y (U y) (V y)) =ᶠ[𝓝 z]
        (fun y => -(2 * Real.pi)⁻¹ * localNormalCurvature a (baseCoordinates y)
          (baseCoordinates (U y)) (baseCoordinates (V y))) := by
      filter_upwards [(isOpen_Iio.preimage hcont).mem_nhds hr] with y hy
      rw [localThomBilinear_small chi a R hcut y hy]
      rfl
    exact (contDiffAt_const.mul (curvature_evaluation_smoothAt a ha U V z hU hV)).congr_of_eventuallyEq he
  · exact localThom_evaluation_smoothAt_off_axis chi a hc ha U V z hz hU hV

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- The same original cutoff and normal connection give a smooth local tensor,
including at the axis, without an added regularity assumption. -/
theorem original_localThom_evaluation_smoothAt (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (s : Completion.Surface d)
    (U V : Model 4 → Model 4) (z : Model 4)
    (hU : ContDiffAt ℝ ∞ U z) (hV : ContDiffAt ℝ ∞ V z) :
    ContDiffAt ℝ ∞ (fun y => localThomBilinear S.cutoff
      (S.metricData.normalConnections s) y (U y) (V y)) z := by
  obtain ⟨R,hR,hcut⟩ := hS.angular.2.2.1
  exact localThom_evaluation_smoothAt S.cutoff (S.metricData.normalConnections s)
    hS.angular.2.1 (hS.metric.2.1.2.1 s) R hR hcut U V z hU hV

/-- On the actual chart complement, this is the negative Cartan derivative of
the original angular form, with the original normalization and cutoff term. -/
theorem original_localThom_cartan (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (s : Completion.Surface d) (z u v : Model 4)
    (hz : z ∈ (S.metricData.normalCharts s).chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    localThomBilinear S.cutoff (S.metricData.normalConnections s) z u v =
      -(fderiv ℝ (fun y : Model 4 => originalAngularPullback S s y v) z u -
        fderiv ℝ (fun y : Model 4 => originalAngularPullback S s y u) z v) /
        (2 * Real.pi) := by
  rw [original_pullback_cartan S hS s z u v hz hn,localThomBilinear_apply]

/-- The local tensor is pulled back by the inverse of the SAME original normal
chart into the actual ambient tangent carrier. Values outside that chart have
no geometric claim here. -/
def chartThom (S : ASDSetup.Raw.{u} d nu omega) (s : Completion.Surface d) :
    AmbientTwoForm S.completion := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro q
  let z := (S.metricData.normalCharts s).chart.symm q
  exact (localThomForm S.cutoff (S.metricData.normalConnections s) z).compContinuousLinearMap
    (fun _ => (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).toContinuousLinearMap.comp
      (mfderiv (𝓡 4) 𝓘(ℝ,Model 4) (S.metricData.normalCharts s).chart.symm q))

theorem chartThom_apply (S : ASDSetup.Raw.{u} d nu omega)
    (s : Completion.Surface d) (q : Completion.Ambient d) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ v : Fin 2 → TangentSpace (𝓡 4) q,
      chartThom S s q v = localThomBilinear S.cutoff (S.metricData.normalConnections s)
        ((S.metricData.normalCharts s).chart.symm q)
        (mfderiv (𝓡 4) 𝓘(ℝ,Model 4) (S.metricData.normalCharts s).chart.symm q (v 0))
        (mfderiv (𝓡 4) 𝓘(ℝ,Model 4) (S.metricData.normalCharts s).chart.symm q (v 1)) := by
  intro v
  rfl

theorem normalChartBase_derivative (S : ASDSetup.Raw.{u} d nu omega)
    (s p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ (S.metricData.normalCharts s).chart.target) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.surfaceCharts
    letI := S.completion.surfaceManifold
    ∀ v : TangentSpace (𝓡 2) p,
      mfderiv (𝓡 2) 𝓘(ℝ,Model 2) (normalChartBase S s) p v =
        baseCoordinates (mfderiv (𝓡 4) 𝓘(ℝ,Model 4) (S.metricData.normalCharts s).chart.symm
          (Completion.surfaceMap d p) (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p v)) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.completion.surfaceCharts
  let := S.completion.surfaceManifold
  intro v
  have hi := (S.metricData.normalCharts s).smooth_inverse.contMDiffAt
    ((S.metricData.normalCharts s).chart.open_target.mem_nhds hp)
  have hs := S.completion.surfaceEmbedding.contMDiff.contMDiffAt (x := p)
  have hb := baseProjection.contDiff.contMDiff.contMDiffAt
    (n := ∞) (x := (S.metricData.normalCharts s).chart.symm (Completion.surfaceMap d p))
  have h1 := mfderiv_comp_apply p (hi.mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp)) v
  have h2 := mfderiv_comp_apply p (hb.mdifferentiableAt (by simp))
    ((hi.comp p hs).mdifferentiableAt (by simp)) v
  rw [h1,mfderiv_eq_fderiv,baseProjection.fderiv] at h2
  exact h2

/-- Restriction of this actual local ambient tensor to the original embedded
surface is the original negative normal-curvature normalization. -/
theorem chartThom_surface_restriction (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (s p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ (S.metricData.normalCharts s).chart.target) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.surfaceCharts
    letI := S.completion.surfaceManifold
    ∀ v : Fin 2 → TangentSpace (𝓡 2) p,
      chartThom S s (Completion.surfaceMap d p)
        (fun i => mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (v i)) =
        -(chartCurvature S s p v) / (2 * Real.pi) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.completion.surfaceCharts
  let := S.completion.surfaceManifold
  intro v
  obtain ⟨R,hR,hcut⟩ := hS.angular.2.2.1
  have hz : normalRadius ((S.metricData.normalCharts s).chart.symm (Completion.surfaceMap d p)) = 0 := by
    apply normalRadius_eq_zero
    apply ((S.metricData.normalCharts s).surface_iff _
      ((S.metricData.normalCharts s).chart.map_target hp)).mp
    rw [(S.metricData.normalCharts s).chart.right_inv hp]
    exact ⟨p,rfl⟩
  rw [chartThom_apply,localThomBilinear_small S.cutoff (S.metricData.normalConnections s) R hcut _
      (by rw [hz]; exact hR)]
  change -(2 * Real.pi)⁻¹ * localNormalCurvature (S.metricData.normalConnections s)
    (normalChartBase S s p)
    (baseCoordinates (mfderiv (𝓡 4) 𝓘(ℝ,Model 4) (S.metricData.normalCharts s).chart.symm
      (Completion.surfaceMap d p) (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (v 0))))
    (baseCoordinates (mfderiv (𝓡 4) 𝓘(ℝ,Model 4) (S.metricData.normalCharts s).chart.symm
      (Completion.surfaceMap d p) (mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap d) p (v 1)))) = _
  rw [← normalChartBase_derivative S s p hp (v 0),
    ← normalChartBase_derivative S s p hp (v 1),chartCurvature_apply,div_eq_mul_inv]
  ring

end KnotHolonomy.ContractRevision20261025.NativeNormalThomLocal
