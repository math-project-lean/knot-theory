import KnotHolonomy.ContractRevision20261025.NativeNormalThomLocal
import KnotHolonomy.ContractRevision20261025.NativeNormalFiberIntegral

/-! Actual normal-chart and normal-disk pullbacks of the qualified local Thom
tensor. Global ambient gluing and the global fiber-output contract are separate. -/
noncomputable section
set_option autoImplicit false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
namespace KnotHolonomy.ContractRevision20261025.NativeNormalDiskThom
open NativeNormalAngularCartan NativeNormalCurvatureTensor NativeNormalThomLocal
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

theorem normalChart_inverse_derivative (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (z : Model 4) (hz : z ∈ C.chart.source) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : Model 4,
      mfderiv (𝓡 4) 𝓘(ℝ,Model 4) C.chart.symm (C.chart z)
        (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart z v) = v := by
  let := G.ambientCharts
  let := G.ambientManifold
  intro v
  have hc := C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hz)
  have hi := C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds (C.chart.map_source hz))
  have he : (C.chart.symm ∘ C.chart) =ᶠ[𝓝 z] (id : Model 4 → Model 4) := by
    filter_upwards [C.chart.open_source.mem_nhds hz] with y hy
    exact C.chart.left_inv hy
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,Model 4)) (I' := 𝓘(ℝ,Model 4))
  have hcomp := mfderiv_comp_apply z (hi.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp)) v
  rw [hd,mfderiv_id] at hcomp
  exact hcomp.symm

theorem chartThom_normalChart_pullback (S : ASDSetup.Raw.{u} d nu omega)
    (s : Completion.Surface d) (z : Model 4)
    (hz : z ∈ (S.metricData.normalCharts s).chart.source) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ v : Fin 2 → Model 4,
      chartThom S s ((S.metricData.normalCharts s).chart z)
        (fun i => mfderiv 𝓘(ℝ,Model 4) (𝓡 4) (S.metricData.normalCharts s).chart z (v i)) =
      localThomForm S.cutoff (S.metricData.normalConnections s) z v := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro v
  rw [chartThom_apply,localThomForm_apply,
    normalChart_inverse_derivative S.completion (S.metricData.normalCharts s) z hz (v 0),
    normalChart_inverse_derivative S.completion (S.metricData.normalCharts s) z hz (v 1),
    (S.metricData.normalCharts s).chart.left_inv hz]

def diskCoordinates (x : Model 2) (r : ℝ) (z : Model 2) : Model 4 :=
  axisCoordinates x + r • normalInclusion z

theorem diskCoordinates_derivative (x : Model 2) (r : ℝ) (z : Model 2) :
    HasFDerivAt (diskCoordinates x r) (r • normalInclusion) z := by
  exact ((normalInclusion.hasFDerivAt).const_smul r).const_add (axisCoordinates x)

theorem diskCoordinates_smooth (x : Model 2) (r : ℝ) :
    ContDiff ℝ ∞ (diskCoordinates x r) := by
  convert! contDiff_const.add ((normalInclusion.contDiff (n := ∞)).const_smul r)

theorem normalDisk_derivative (G : Completion.Geometry d) (C : AdaptedNormalChart G)
    (x : Model 2) (r : ℝ) (z : Model 2) (hz : diskCoordinates x r z ∈ C.chart.source) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : Model 2,
      mfderiv 𝓘(ℝ,Model 2) (𝓡 4) (normalDisk G C x r) z v =
        mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart (diskCoordinates x r z) (r • normalInclusion v) := by
  let := G.ambientCharts
  let := G.ambientManifold
  intro v
  have hc := C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hz)
  have hd := (diskCoordinates_smooth x r).contMDiff.contMDiffAt (x := z)
  have he := mfderiv_comp_apply z (hc.mdifferentiableAt (by simp))
    (hd.mdifferentiableAt (by simp)) v
  rw [mfderiv_eq_fderiv,(diskCoordinates_derivative x r z).fderiv] at he
  exact he

/-- This is the literal original normalDisk pullback, including its actual
radius scaling in both tangent arguments. -/
theorem chartThom_normalDisk_pullback (S : ASDSetup.Raw.{u} d nu omega)
    (s : Completion.Surface d) (x : Model 2) (r : ℝ) (z : Model 2)
    (hz : diskCoordinates x r z ∈ (S.metricData.normalCharts s).chart.source) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ v : Fin 2 → Model 2,
      chartThom S s (normalDisk S.completion (S.metricData.normalCharts s) x r z)
        (fun i => mfderiv 𝓘(ℝ,Model 2) (𝓡 4)
          (normalDisk S.completion (S.metricData.normalCharts s) x r) z (v i)) =
      localThomForm S.cutoff (S.metricData.normalConnections s) (diskCoordinates x r z)
        (fun i => r • normalInclusion (v i)) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro v
  simp_rw [normalDisk_derivative S.completion (S.metricData.normalCharts s) x r z hz]
  exact chartThom_normalChart_pullback S s (diskCoordinates x r z) hz
    (fun i => r • normalInclusion (v i))

theorem normalInclusion_formula (v : Model 2) :
    normalInclusion v = v 0 • EuclideanSpace.basisFun (Fin 4) ℝ 2 +
      v 1 • EuclideanSpace.basisFun (Fin 4) ℝ 3 := by
  change (inner ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0) v) •
      EuclideanSpace.basisFun (Fin 4) ℝ 2 +
    (inner ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 1) v) •
      EuclideanSpace.basisFun (Fin 4) ℝ 3 = _
  simp [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.basisFun_apply,
    dotProduct,Fin.sum_univ_two]

theorem normalInclusion_two (v : Model 2) : normalInclusion v 2 = v 0 := by
  simp [normalInclusion_formula,EuclideanSpace.basisFun_apply]

theorem normalInclusion_three (v : Model 2) : normalInclusion v 3 = v 1 := by
  simp [normalInclusion_formula,EuclideanSpace.basisFun_apply]

theorem base_normalInclusion (v : Model 2) : baseCoordinates (normalInclusion v) = 0 := by
  rw [NativeNormalMeridianPaths.base_formula]
  simp [normalInclusion_formula,EuclideanSpace.basisFun_apply]

theorem diskCoordinates_two (x : Model 2) (r : ℝ) (z : Model 2) :
    diskCoordinates x r z 2 = r * z 0 := by
  simp [diskCoordinates,NativeNormalMeridianPaths.axis_formula,
    normalInclusion_formula,EuclideanSpace.basisFun_apply]

theorem diskCoordinates_three (x : Model 2) (r : ℝ) (z : Model 2) :
    diskCoordinates x r z 3 = r * z 1 := by
  simp [diskCoordinates,NativeNormalMeridianPaths.axis_formula,
    normalInclusion_formula,EuclideanSpace.basisFun_apply]

theorem normal_plane_norm_sq (z : Model 2) : ‖z‖ ^ 2 = (z 0)^2 + (z 1)^2 := by
  rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,Fin.sum_univ_two,pow_two]

theorem diskCoordinates_radius (x : Model 2) (r : ℝ) (z : Model 2) :
    normalRadius (diskCoordinates x r z) = |r| * ‖z‖ := by
  change Real.sqrt ((diskCoordinates x r z 2)^2 + (diskCoordinates x r z 3)^2) = _
  rw [diskCoordinates_two,diskCoordinates_three]
  have hs : (r * z 0)^2 + (r * z 1)^2 = (r * ‖z‖)^2 := by
    simp only [mul_pow,normal_plane_norm_sq]
    ring
  rw [hs,Real.sqrt_sq_eq_abs,abs_mul,abs_of_nonneg (norm_nonneg z)]

/-- The actual local tensor on the original vertical normal plane is exactly
the radial cutoff derivative times the positive ordered determinant. -/
theorem localThom_vertical (chi : ℝ → ℝ) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z : Model 4) (u v : Model 2) :
    localThomBilinear chi a z (normalInclusion u) (normalInclusion v) =
      -(deriv chi (normalRadius z) * (u 0 * v 1 - u 1 * v 0)) /
        (2 * Real.pi * normalRadius z) := by
  rw [localThomBilinear_apply,base_normalInclusion,base_normalInclusion]
  have hzero : localNormalCurvature a (baseCoordinates z) 0 0 = 0 := by
    change (fderiv ℝ a (baseCoordinates z) 0) 0 -
      (fderiv ℝ a (baseCoordinates z) 0) 0 = 0
    exact sub_self _
  simp only [hzero,map_zero,mul_zero,zero_add,add_zero]
  have hr (w : Model 2) : radialCoefficient z (normalInclusion w) =
      (z 2 * w 0 + z 3 * w 1) / normalRadius z := by
    change (z 2 * normalInclusion w 2 + z 3 * normalInclusion w 3) / normalRadius z = _
    rw [normalInclusion_two,normalInclusion_three]
  have ha (w : Model 2) : angularCoefficient z (normalInclusion w) =
      (z 2 * w 1 - z 3 * w 0) / ((z 2)^2 + (z 3)^2) := by
    change (z 2 * normalInclusion w 3 - z 3 * normalInclusion w 2) / _ = _
    rw [normalInclusion_two,normalInclusion_three]
  rw [hr,hr,ha,ha]
  by_cases hz : z 2 = 0 ∧ z 3 = 0
  · rw [normalRadius_eq_zero z hz,hz.1,hz.2]
    simp
  · field_simp [Real.pi_ne_zero,ne_of_gt (normal_radius_pos z hz),normal_square_ne_zero z hz]
    ring

/-- Both actual normal tangent arguments carry the original radius. Their
positive ordered determinant gives the literal unit-disk radial density. -/
theorem localThom_unit_disk_density (chi : ℝ → ℝ) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (x : Model 2) (r : ℝ) (hr : 0 < r) (z : Model 2) :
    localThomForm chi a (diskCoordinates x r z)
      (fun i => r • normalInclusion (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      -(r * deriv chi (r * ‖z‖)) / (2 * Real.pi * ‖z‖) := by
  rw [localThomForm_apply]
  simp only [map_smul,smul_apply,smul_eq_mul]
  rw [localThom_vertical,diskCoordinates_radius,abs_of_pos hr]
  norm_num [EuclideanSpace.basisFun_apply]
  by_cases hz : z = 0
  · subst z
    simp
  · field_simp [Real.pi_ne_zero,ne_of_gt hr,norm_ne_zero_iff.mpr hz]

/-- Density of the SAME chartThom tensor pulled back through the SAME original
normalDisk, with no substituted map, orientation, measure, or radius. -/
theorem chartThom_normalDisk_density (S : ASDSetup.Raw.{u} d nu omega)
    (s : Completion.Surface d) (x : Model 2) (r : ℝ) (hr : 0 < r) (z : Model 2)
    (hz : diskCoordinates x r z ∈ (S.metricData.normalCharts s).chart.source) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    chartThom S s (normalDisk S.completion (S.metricData.normalCharts s) x r z)
      (fun i => mfderiv 𝓘(ℝ,Model 2) (𝓡 4)
        (normalDisk S.completion (S.metricData.normalCharts s) x r) z
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      -(r * deriv S.cutoff (r * ‖z‖)) / (2 * Real.pi * ‖z‖) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  rw [chartThom_normalDisk_pullback S s x r z hz]
  exact localThom_unit_disk_density S.cutoff (S.metricData.normalConnections s) x r hr z

/-- The original normalDiskIntegral is one for the actual local Thom tensor
of that same chart, under exactly the original radius/cutoff/domain conditions.
The construction of one global ambient tensor remains a separate obligation. -/
theorem chartThom_normalDiskIntegral (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (s : Completion.Surface d) (x : Model 2)
    (r : ℝ) (hr : 0 < r) (htail : S.cutoff r = 0)
    (hsource : ∀ z ∈ Metric.closedBall (0 : Model 2) 1,
      axisCoordinates x + r • normalInclusion z ∈
        (S.metricData.normalCharts s).chart.source) :
    normalDiskIntegral S.completion (chartThom S s) (S.metricData.normalCharts s) x r = 1 := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  change (∫ z in Metric.closedBall (0 : Model 2) 1,
    chartThom S s (normalDisk S.completion (S.metricData.normalCharts s) x r z)
      (fun i => mfderiv 𝓘(ℝ,Model 2) (𝓡 4)
        (normalDisk S.completion (S.metricData.normalCharts s) x r) z
        (EuclideanSpace.basisFun (Fin 2) ℝ i))) = 1
  calc
    _ = ∫ z in Metric.closedBall (0 : Model 2) 1,
        -(r * deriv S.cutoff (r * ‖z‖)) / (2 * Real.pi * ‖z‖) := by
      apply setIntegral_congr_fun measurableSet_closedBall
      intro z hz
      exact chartThom_normalDisk_density S s x r hr z (hsource z hz)
    _ = 1 := (NativeNormalFiberIntegral.original_unit_normal_cutoff_integral S hS r htail).2

/-- Actual integrability of the same pulled-back tensor on the same original
unit disk follows from its nonzero Bochner integral. -/
theorem chartThom_normalDisk_integrable (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (s : Completion.Surface d) (x : Model 2)
    (r : ℝ) (hr : 0 < r) (htail : S.cutoff r = 0)
    (hsource : ∀ z ∈ Metric.closedBall (0 : Model 2) 1,
      axisCoordinates x + r • normalInclusion z ∈
        (S.metricData.normalCharts s).chart.source) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    IntegrableOn (fun z : Model 2 =>
      chartThom S s (normalDisk S.completion (S.metricData.normalCharts s) x r z)
        (fun i => mfderiv 𝓘(ℝ,Model 2) (𝓡 4)
          (normalDisk S.completion (S.metricData.normalCharts s) x r) z
          (EuclideanSpace.basisFun (Fin 2) ℝ i)))
      (Metric.closedBall (0 : Model 2) 1) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  by_contra hn
  have hz := integral_undef hn
  have hp := chartThom_normalDiskIntegral S hS s x r hr htail hsource
  exact one_ne_zero (hp.symm.trans hz)

end KnotHolonomy.ContractRevision20261025.NativeNormalDiskThom
