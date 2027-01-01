import Mathlib.Analysis.Calculus.Deriv.Inv
import KnotHolonomy.ContractRevision20261025.NativeNormalMeridianTangent

/-! Exact off-axis Cartan calculation for the original normal angular form.
The actual chart pullback retains both the cutoff derivative and the supplied
normal connection. One common small radius comes from the original angular
model. Global curvature gluing, Thom extension and characteristic integrality
are separate obligations and are not constructed in this module. -/
noncomputable section
set_option autoImplicit false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
namespace KnotHolonomy.ContractRevision20261025.NativeNormalAngularCartan

def coordinateProjection (i : Fin 4) : Model 4 →L[ℝ] ℝ := EuclideanSpace.proj i

theorem coordinateProjection_apply (i : Fin 4) (z : Model 4) :
    coordinateProjection i z = z i := rfl

theorem normal_square_ne_zero (z : Model 4) (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    (z 2)^2 + (z 3)^2 ≠ 0 := by
  intro h
  apply hz
  constructor <;> nlinarith [sq_nonneg (z 2),sq_nonneg (z 3)]

theorem angular_hasFDerivAt (z w : Model 4) (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    HasFDerivAt (fun y : Model 4 => angularCoefficient y w)
      ((z 2 * w 3 - z 3 * w 2) •
          ((-1 / ((z 2)^2 + (z 3)^2)^2) •
            ((2 * z 2) • coordinateProjection 2 + (2 * z 3) • coordinateProjection 3)) +
        (((z 2)^2 + (z 3)^2)⁻¹) •
          (w 3 • coordinateProjection 2 - w 2 • coordinateProjection 3)) z := by
  have h2 : HasFDerivAt (fun y : Model 4 => y 2) (coordinateProjection 2) z :=
    (coordinateProjection 2).hasFDerivAt
  have h3 : HasFDerivAt (fun y : Model 4 => y 3) (coordinateProjection 3) z :=
    (coordinateProjection 3).hasFDerivAt
  have hn := (h2.mul_const (w 3)).sub (h3.mul_const (w 2))
  have hd := (h2.pow 2).add (h3.pow 2)
  have hi := ((hasDerivAt_id ((z 2)^2 + (z 3)^2)).inv
    (normal_square_ne_zero z hz)).comp_hasFDerivAt z hd
  convert! hn.mul hi using 1
  norm_num only [div_eq_mul_inv,Function.comp_apply,Pi.sub_apply,Pi.add_apply,
      Pi.inv_apply,id_eq,Nat.reduceSub,pow_one,Nat.cast_ofNat,nsmul_eq_mul]

theorem angular_fderiv_apply (z u w : Model 4) (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    fderiv ℝ (fun y : Model 4 => angularCoefficient y w) z u =
      (z 2 * w 3 - z 3 * w 2) *
          (-1 / ((z 2)^2 + (z 3)^2)^2) * (2 * z 2 * u 2 + 2 * z 3 * u 3) +
        (((z 2)^2 + (z 3)^2)⁻¹) * (w 3 * u 2 - w 2 * u 3) := by
  rw [(angular_hasFDerivAt z w hz).fderiv]
  simp only [add_apply,sub_apply,smul_apply,coordinateProjection_apply,smul_eq_mul]
  ring

theorem angular_cartan_closed (z u w : Model 4) (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    fderiv ℝ (fun y : Model 4 => angularCoefficient y w) z u -
      fderiv ℝ (fun y : Model 4 => angularCoefficient y u) z w = 0 := by
  rw [angular_fderiv_apply z u w hz,angular_fderiv_apply z w u hz]
  have hn := normal_square_ne_zero z hz
  field_simp [hn]
  ring

def baseProjection : Model 4 →L[ℝ] Model 2 :=
  (coordinateProjection 0).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
    (coordinateProjection 1).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 1)

theorem baseProjection_apply (z : Model 4) : baseProjection z = baseCoordinates z := by
  rw [NativeNormalMeridianPaths.base_formula]
  rfl

theorem base_hasFDerivAt (z : Model 4) :
    HasFDerivAt baseCoordinates baseProjection z := by
  convert! baseProjection.hasFDerivAt using 1

theorem normal_connection_hasFDerivAt (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z w : Model 4) (ha : DifferentiableAt ℝ a (baseCoordinates z)) :
    HasFDerivAt (fun y : Model 4 => a (baseCoordinates y) (baseCoordinates w))
      (((fderiv ℝ a (baseCoordinates z)).comp baseProjection).flip (baseCoordinates w)) z := by
  have hc := ha.hasFDerivAt.comp z (base_hasFDerivAt z)
  convert! hc.clm_apply (hasFDerivAt_const (baseCoordinates w) z) using 1
  simp

theorem normal_connection_fderiv_apply (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z u w : Model 4) (ha : DifferentiableAt ℝ a (baseCoordinates z)) :
    fderiv ℝ (fun y : Model 4 => a (baseCoordinates y) (baseCoordinates w)) z u =
      (fderiv ℝ a (baseCoordinates z) (baseCoordinates u)) (baseCoordinates w) := by
  rw [(normal_connection_hasFDerivAt a z w ha).fderiv]
  simp only [ContinuousLinearMap.flip_apply,ContinuousLinearMap.comp_apply,baseProjection_apply]

theorem connection_cartan (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u w : Model 4)
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) (ha : DifferentiableAt ℝ a (baseCoordinates z)) :
    fderiv ℝ (fun y : Model 4 => angularCoefficient y w +
      a (baseCoordinates y) (baseCoordinates w)) z u -
    fderiv ℝ (fun y : Model 4 => angularCoefficient y u +
      a (baseCoordinates y) (baseCoordinates u)) z w =
      localNormalCurvature a (baseCoordinates z) (baseCoordinates u) (baseCoordinates w) := by
  change (fderiv ℝ ((fun y : Model 4 => angularCoefficient y w) +
    (fun y : Model 4 => a (baseCoordinates y) (baseCoordinates w))) z) u -
    (fderiv ℝ ((fun y : Model 4 => angularCoefficient y u) +
    (fun y : Model 4 => a (baseCoordinates y) (baseCoordinates u))) z) w = _
  rw [fderiv_add (angular_hasFDerivAt z w hz).differentiableAt
        (normal_connection_hasFDerivAt a z w ha).differentiableAt,
      fderiv_add (angular_hasFDerivAt z u hz).differentiableAt
        (normal_connection_hasFDerivAt a z u ha).differentiableAt]
  simp only [add_apply,normal_connection_fderiv_apply a z u w ha,
    normal_connection_fderiv_apply a z w u ha]
  have hc := angular_cartan_closed z u w hz
  change _ = (fderiv ℝ a (baseCoordinates z) (baseCoordinates u)) (baseCoordinates w) -
    (fderiv ℝ a (baseCoordinates z) (baseCoordinates w)) (baseCoordinates u)
  linarith

theorem normal_radius_pos (z : Model 4) (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    0 < normalRadius z := by
  change 0 < Real.sqrt ((z 2)^2 + (z 3)^2)
  apply Real.sqrt_pos.mpr
  have hn := normal_square_ne_zero z hz
  exact lt_of_le_of_ne (add_nonneg (sq_nonneg (z 2)) (sq_nonneg (z 3))) (Ne.symm hn)

theorem normal_radius_hasFDerivAt (z : Model 4) (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    HasFDerivAt normalRadius
      ((1 / (2 * normalRadius z)) •
        ((2 * z 2) • coordinateProjection 2 + (2 * z 3) • coordinateProjection 3)) z := by
  have h2 : HasFDerivAt (fun y : Model 4 => y 2) (coordinateProjection 2) z :=
    (coordinateProjection 2).hasFDerivAt
  have h3 : HasFDerivAt (fun y : Model 4 => y 3) (coordinateProjection 3) z :=
    (coordinateProjection 3).hasFDerivAt
  have hd := (h2.pow 2).add (h3.pow 2)
  convert! (Real.hasDerivAt_sqrt (normal_square_ne_zero z hz)).comp_hasFDerivAt z hd using 1
  norm_num only [Pi.add_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat,nsmul_eq_mul]
  rfl

theorem normal_radius_fderiv_apply (z u : Model 4) (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    fderiv ℝ normalRadius z u = radialCoefficient z u := by
  rw [(normal_radius_hasFDerivAt z hz).fderiv]
  simp only [smul_apply,add_apply,coordinateProjection_apply,smul_eq_mul]
  change 1 / (2 * normalRadius z) * (2 * z 2 * u 2 + 2 * z 3 * u 3) =
    (z 2 * u 2 + z 3 * u 3) / normalRadius z
  field_simp [(normal_radius_pos z hz).ne']

theorem cutoff_angular_fderiv_apply (chi : ℝ → ℝ)
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u w : Model 4)
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) (ha : DifferentiableAt ℝ a (baseCoordinates z))
    (hchi : DifferentiableAt ℝ chi (normalRadius z)) :
    fderiv ℝ (fun y : Model 4 => chi (normalRadius y) *
      (angularCoefficient y w + a (baseCoordinates y) (baseCoordinates w))) z u =
      chi (normalRadius z) *
        fderiv ℝ (fun y : Model 4 => angularCoefficient y w +
          a (baseCoordinates y) (baseCoordinates w)) z u +
      (deriv chi (normalRadius z) * radialCoefficient z u) *
        (angularCoefficient z w + a (baseCoordinates z) (baseCoordinates w)) := by
  let F : Model 4 → ℝ := fun y => angularCoefficient y w +
    a (baseCoordinates y) (baseCoordinates w)
  have hF : DifferentiableAt ℝ F z :=
    (angular_hasFDerivAt z w hz).differentiableAt.add
      (normal_connection_hasFDerivAt a z w ha).differentiableAt
  have hr := (normal_radius_hasFDerivAt z hz).differentiableAt
  have hc := hchi.hasDerivAt.comp_hasFDerivAt z hr.hasFDerivAt
  change (fderiv ℝ ((chi ∘ normalRadius) * F) z) u =
    chi (normalRadius z) * (fderiv ℝ F z) u +
    (deriv chi (normalRadius z) * radialCoefficient z u) * F z
  rw [fderiv_mul hc.differentiableAt hF]
  simp only [add_apply,smul_apply,smul_eq_mul,Function.comp_apply]
  rw [hc.fderiv]
  simp only [smul_apply,smul_eq_mul,normal_radius_fderiv_apply z u hz]
  ring

theorem cutoff_angular_cartan (chi : ℝ → ℝ)
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u w : Model 4)
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) (ha : DifferentiableAt ℝ a (baseCoordinates z))
    (hchi : DifferentiableAt ℝ chi (normalRadius z)) :
    fderiv ℝ (fun y : Model 4 => chi (normalRadius y) *
      (angularCoefficient y w + a (baseCoordinates y) (baseCoordinates w))) z u -
    fderiv ℝ (fun y : Model 4 => chi (normalRadius y) *
      (angularCoefficient y u + a (baseCoordinates y) (baseCoordinates u))) z w =
      chi (normalRadius z) *
        localNormalCurvature a (baseCoordinates z) (baseCoordinates u) (baseCoordinates w) +
      deriv chi (normalRadius z) *
        (radialCoefficient z u *
            (angularCoefficient z w + a (baseCoordinates z) (baseCoordinates w)) -
          radialCoefficient z w *
            (angularCoefficient z u + a (baseCoordinates z) (baseCoordinates u))) := by
  rw [cutoff_angular_fderiv_apply chi a z u w hz ha hchi,
    cutoff_angular_fderiv_apply chi a z w u hz ha hchi]
  have h := connection_cartan a z u w hz ha
  linear_combination (chi (normalRadius z)) * h

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

theorem original_normal_connection_cartan (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (s : Completion.Surface d) (z u w : Model 4)
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    fderiv ℝ (fun y : Model 4 => angularCoefficient y w +
      S.metricData.normalConnections s (baseCoordinates y) (baseCoordinates w)) z u -
    fderiv ℝ (fun y : Model 4 => angularCoefficient y u +
      S.metricData.normalConnections s (baseCoordinates y) (baseCoordinates u)) z w =
      localNormalCurvature (S.metricData.normalConnections s) (baseCoordinates z)
        (baseCoordinates u) (baseCoordinates w) := by
  exact connection_cartan (S.metricData.normalConnections s) z u w hz
    ((hS.metric.2.1.2.1 s).differentiable (by simp)).differentiableAt

/-- The literal pullback of THIS angular form by THIS normal chart. The value
outside the chart or on the removed axis is only an auxiliary extension; every
derivative theorem below is at an interior off-axis point. -/
def originalAngularPullback (S : ASDSetup.Raw.{u} d nu omega)
    (s : Completion.Surface d) (z w : Model 4) : ℝ := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact if hz : z ∈ (S.metricData.normalCharts s).chart.source then
    if hn : ¬ (z 2 = 0 ∧ z 3 = 0) then
      S.angularForm
        (normalChartPoint S.completion (S.metricData.normalCharts s) z hz hn)
        (normalChartVector S.completion (S.metricData.normalCharts s) z hz hn w)
    else 0
  else 0

theorem original_pullback_formula (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (s : Completion.Surface d) (z w : Model 4)
    (hz : z ∈ (S.metricData.normalCharts s).chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    originalAngularPullback S s z w = S.cutoff (normalRadius z) *
      (angularCoefficient z w +
        S.metricData.normalConnections s (baseCoordinates z) (baseCoordinates w)) := by
  classical
  unfold originalAngularPullback
  rw [dite_eq_left hz,dite_eq_left hn]
  exact hS.angular.2.2.2.2.2 s z hz hn w

theorem off_axis_eventually (z : Model 4) (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    ∀ᶠ y : Model 4 in 𝓝 z, ¬ (y 2 = 0 ∧ y 3 = 0) := by
  have hc : Continuous (fun y : Model 4 => (y 2)^2 + (y 3)^2) := by fun_prop
  have hp : 0 < (z 2)^2 + (z 3)^2 :=
    lt_of_le_of_ne (add_nonneg (sq_nonneg (z 2)) (sq_nonneg (z 3)))
      (Ne.symm (normal_square_ne_zero z hz))
  filter_upwards [(isOpen_Ioi.preimage hc).mem_nhds hp] with y hy
  intro haxis
  have hn : (y 2)^2 + (y 3)^2 ≠ 0 := ne_of_gt hy
  apply hn
  simp only [haxis.1,haxis.2,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_add]

theorem original_pullback_eventuallyEq (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (s : Completion.Surface d) (z w : Model 4)
    (hz : z ∈ (S.metricData.normalCharts s).chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    (fun y : Model 4 => originalAngularPullback S s y w) =ᶠ[𝓝 z]
      (fun y : Model 4 => S.cutoff (normalRadius y) *
        (angularCoefficient y w +
          S.metricData.normalConnections s (baseCoordinates y) (baseCoordinates w))) := by
  filter_upwards [(S.metricData.normalCharts s).chart.open_source.mem_nhds hz,
    off_axis_eventually z hn] with y hy hny
  exact original_pullback_formula S hS s y w hy hny

theorem original_pullback_fderiv (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (s : Completion.Surface d) (z w : Model 4)
    (hz : z ∈ (S.metricData.normalCharts s).chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    fderiv ℝ (fun y : Model 4 => originalAngularPullback S s y w) z =
      fderiv ℝ (fun y : Model 4 => S.cutoff (normalRadius y) *
        (angularCoefficient y w +
          S.metricData.normalConnections s (baseCoordinates y) (baseCoordinates w))) z := by
  exact (original_pullback_eventuallyEq S hS s z w hz hn).fderiv_eq

theorem original_pullback_cartan (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (s : Completion.Surface d) (z u w : Model 4)
    (hz : z ∈ (S.metricData.normalCharts s).chart.source)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    fderiv ℝ (fun y : Model 4 => originalAngularPullback S s y w) z u -
    fderiv ℝ (fun y : Model 4 => originalAngularPullback S s y u) z w =
      S.cutoff (normalRadius z) *
        localNormalCurvature (S.metricData.normalConnections s) (baseCoordinates z)
          (baseCoordinates u) (baseCoordinates w) +
      deriv S.cutoff (normalRadius z) *
        (radialCoefficient z u *
            (angularCoefficient z w + S.metricData.normalConnections s
              (baseCoordinates z) (baseCoordinates w)) -
          radialCoefficient z w *
            (angularCoefficient z u + S.metricData.normalConnections s
              (baseCoordinates z) (baseCoordinates u))) := by
  rw [original_pullback_fderiv S hS s z w hz hn,
    original_pullback_fderiv S hS s z u hz hn]
  exact cutoff_angular_cartan S.cutoff (S.metricData.normalConnections s) z u w hn
    ((hS.metric.2.1.2.1 s).differentiable (by simp)).differentiableAt
    (hS.angular.2.1.differentiable (by simp)).differentiableAt

theorem cutoff_deriv_zero (chi : ℝ → ℝ) (R r : ℝ)
    (hcut : ∀ x : ℝ, 0 ≤ x → x ≤ R → chi x = 1)
    (hr : 0 < r) (hrR : r < R) : deriv chi r = 0 := by
  have he : chi =ᶠ[𝓝 r] (fun _ : ℝ => (1 : ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show r ∈ Ioo 0 R from ⟨hr,hrR⟩)] with x hx
    exact hcut x hx.1.le hx.2.le
  simpa only [deriv_const] using he.deriv_eq

/-- One radius supplied by the actual angular model works in every original
normal chart. This is a local Cartan statement, not a global Euler integral. -/
theorem original_small_pullback_cartan (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) :
    ∃ R : ℝ, 0 < R ∧ ∀ (s : Completion.Surface d) (z u w : Model 4),
      z ∈ (S.metricData.normalCharts s).chart.source →
      ¬ (z 2 = 0 ∧ z 3 = 0) → normalRadius z < R →
      fderiv ℝ (fun y : Model 4 => originalAngularPullback S s y w) z u -
      fderiv ℝ (fun y : Model 4 => originalAngularPullback S s y u) z w =
        localNormalCurvature (S.metricData.normalConnections s) (baseCoordinates z)
          (baseCoordinates u) (baseCoordinates w) := by
  obtain ⟨R,hR,hcut⟩ := hS.angular.2.2.1
  refine ⟨R,hR,?_⟩
  intro s z u w hz hn hr
  rw [original_pullback_cartan S hS s z u w hz hn,
    hcut (normalRadius z) (normal_radius_pos z hn).le hr.le,
    cutoff_deriv_zero S.cutoff R (normalRadius z) hcut (normal_radius_pos z hn) hr]
  simp only [one_mul,zero_mul,add_zero]

end KnotHolonomy.ContractRevision20261025.NativeNormalAngularCartan
