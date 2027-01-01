import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCoveredMetric
import KnotHolonomy.Dots.Development.SphereIntegration.TubeCoordinateIntegration
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecificLimits.Basic

/-! Radial cutoffs on the literal original three-dimensional tube source.
The explicit radial bump is invariant under the original finite normal
cover, including its zero section. The source retains its actual norms. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalTwoFrame KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis

def nativeTubeRadialBump (x : E2) : ℝ :=
  Real.smoothTransition ((4 - ‖x‖^2)/3)

theorem nativeTubeRadialBump_contDiff : ContDiff ℝ ∞ nativeTubeRadialBump :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 3)

theorem nativeTubeRadialBump_bounds (x : E2) :
    0 ≤ nativeTubeRadialBump x ∧ nativeTubeRadialBump x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem nativeTubeRadialBump_one (x : E2) (hx : ‖x‖ ≤ 1) :
    nativeTubeRadialBump x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  nlinarith [norm_nonneg x]

theorem nativeTubeRadialBump_zero (x : E2) (hx : 2 ≤ ‖x‖) :
    nativeTubeRadialBump x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith [norm_nonneg x]

theorem nativeTubeRadialBump_hasCompactSupport : HasCompactSupport nativeTubeRadialBump := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E2) 2)
  intro x hx
  by_contra hn
  have hh : 2 ≤ ‖x‖ := (lt_of_not_ge (by simpa only [Metric.mem_closedBall,dist_zero_right] using hn)).le
  exact hx (nativeTubeRadialBump_zero x hh)

def nativeTubeAxisCutoff (r : ℝ) (x : R3) : ℝ :=
  1 - nativeTubeRadialBump (r⁻¹ • tubeBaseNormalCoordinates x)

def nativeTubeSourceAxisCutoff (r : ℝ) (x : Source) : ℝ :=
  1 - nativeTubeRadialBump (r⁻¹ • x.2)

theorem nativeTubeAxisCutoff_eq_source (r : ℝ) (x : R3) :
    nativeTubeAxisCutoff r x = nativeTubeSourceAxisCutoff r (tubeCartesianSource x) := rfl

theorem nativeTubeSourceAxisCutoff_cover (r : ℝ) (n : ℕ) (x : Source) :
    nativeTubeSourceAxisCutoff r (tubeSourceCover n x) = nativeTubeSourceAxisCutoff r x := by
  simp only [nativeTubeSourceAxisCutoff,tubeSourceCover,nativeTubeRadialBump,
    norm_smul,NormalCone.coverMap_norm]

theorem nativeTubeSourceAxisCutoff_contMDiff (r : ℝ) :
    ContMDiff sourceModel 𝓘(ℝ,ℝ) ∞ (nativeTubeSourceAxisCutoff r) := by
  exact contMDiff_const.sub ((nativeTubeRadialBump_contDiff.comp
    (contDiff_id.const_smul r⁻¹)).contMDiff.comp contMDiff_snd)

theorem nativeTubeAxisCutoff_contDiff (r : ℝ) :
    ContDiff ℝ ∞ (nativeTubeAxisCutoff r) :=
  contDiff_const.sub (nativeTubeRadialBump_contDiff.comp
    (tubeBaseNormalCoordinates.contDiff.const_smul r⁻¹))

theorem nativeTubeAxisCutoff_bounds (r : ℝ) (x : R3) :
    0 ≤ nativeTubeAxisCutoff r x ∧ nativeTubeAxisCutoff r x ≤ 1 := by
  have h := nativeTubeRadialBump_bounds (r⁻¹ • tubeBaseNormalCoordinates x)
  dsimp only [nativeTubeAxisCutoff]
  constructor <;> linarith

theorem nativeTubeAxisCutoff_zero (r : ℝ) (hr : 0 < r) (x : R3)
    (hx : ‖tubeBaseNormalCoordinates x‖ ≤ r) : nativeTubeAxisCutoff r x = 0 := by
  have hn : ‖r⁻¹ • tubeBaseNormalCoordinates x‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr]
    simpa only [div_eq_mul_inv,mul_comm] using (div_le_one hr).mpr hx
  simp only [nativeTubeAxisCutoff,nativeTubeRadialBump_one _ hn,sub_self]

theorem nativeTubeAxisCutoff_one (r : ℝ) (hr : 0 < r) (x : R3)
    (hx : 2*r ≤ ‖tubeBaseNormalCoordinates x‖) : nativeTubeAxisCutoff r x = 1 := by
  have hn : 2 ≤ ‖r⁻¹ • tubeBaseNormalCoordinates x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr]
    simpa only [div_eq_mul_inv,mul_comm] using (le_div_iff₀ hr).mpr hx
  simp only [nativeTubeAxisCutoff,nativeTubeRadialBump_zero _ hn,sub_zero]

theorem nativeTubeAxisCutoff_eventually_zero (r : ℝ) (hr : 0 < r) (x : R3)
    (hx : tubeBaseNormalCoordinates x = 0) :
    nativeTubeAxisCutoff r =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
  have h : ∀ᶠ y in 𝓝 x, ‖tubeBaseNormalCoordinates y‖ < r :=
    (tubeBaseNormalCoordinates.continuous.norm.continuousAt.eventually
      (gt_mem_nhds (by simpa only [hx,norm_zero] using hr)))
  filter_upwards [h] with y hy
  exact nativeTubeAxisCutoff_zero r hr y hy.le

theorem nativeTubeAxisCutoff_uniform_fderiv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ), 0 < r → ∀ x : R3,
      ‖fderiv ℝ (nativeTubeAxisCutoff r) x‖ ≤ C/r := by
  have hb := nativeTubeRadialBump_contDiff
  have hs : HasCompactSupport (fderiv ℝ nativeTubeRadialBump) :=
    nativeTubeRadialBump_hasCompactSupport.fderiv (𝕜 := ℝ)
  obtain ⟨L,hL⟩ := hs.exists_bound_of_continuous (hb.continuous_fderiv (by simp))
  let B := max 1 L
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hder (w : E2) : ‖fderiv ℝ nativeTubeRadialBump w‖ ≤ B :=
    (hL w).trans (le_max_right _ _)
  refine ⟨1+B*‖tubeBaseNormalCoordinates‖,by positivity,?_⟩
  intro r hr x
  let S : R3 →L[ℝ] E2 := r⁻¹ • tubeBaseNormalCoordinates
  have hcomp : fderiv ℝ (nativeTubeAxisCutoff r) x =
      -((fderiv ℝ nativeTubeRadialBump (S x)).comp S) := by
    change fderiv ℝ (fun y => 1-nativeTubeRadialBump (S y)) x = _
    rw [fderiv_const_sub]
    change -(fderiv ℝ (nativeTubeRadialBump ∘ S) x) = _
    rw [fderiv_comp x (hb.differentiable (by simp) (S x)) S.differentiableAt,S.fderiv]
  rw [hcomp,norm_neg]
  calc
    _ ≤ ‖fderiv ℝ nativeTubeRadialBump (S x)‖ * ‖S‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ B * ‖S‖ := mul_le_mul_of_nonneg_right (hder (S x)) (norm_nonneg _)
    _ = (B*‖tubeBaseNormalCoordinates‖)/r := by
      simp only [S,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr]
      ring
    _ ≤ (1+B*‖tubeBaseNormalCoordinates‖)/r :=
      div_le_div_of_nonneg_right (by linarith) hr.le

theorem nativeTubeAxisCutoff_fderiv_zero (r : ℝ) (hr : 0 < r) (x : R3)
    (hx : 2*r < ‖tubeBaseNormalCoordinates x‖) :
    fderiv ℝ (nativeTubeAxisCutoff r) x = 0 := by
  have hn : ∀ᶠ y in 𝓝 x, 2*r < ‖tubeBaseNormalCoordinates y‖ :=
    tubeBaseNormalCoordinates.continuous.norm.continuousAt.eventually (lt_mem_nhds hx)
  have he : nativeTubeAxisCutoff r =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [hn] with y hy
    exact nativeTubeAxisCutoff_one r hr y hy.le
  rw [he.fderiv_eq,fderiv_const_apply]

theorem nativeTubeAxisCutoff_eventually_one
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hlim : Tendsto r atTop (𝓝 0))
    (x : R3) (hx : tubeBaseNormalCoordinates x ≠ 0) :
    ∀ᶠ n in atTop, nativeTubeAxisCutoff (r n) x = 1 := by
  have hp : 0 < ‖tubeBaseNormalCoordinates x‖ := norm_pos_iff.mpr hx
  have ht : Tendsto (fun n => 2*r n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul hlim :
      Tendsto (fun n => (2 : ℝ)*r n) atTop (𝓝 ((2 : ℝ)*0)))
  filter_upwards [ht.eventually (gt_mem_nhds hp)] with n hn
  exact nativeTubeAxisCutoff_one (r n) (hr n) x hn.le

end KnotHolonomy.ContractRevision20261020.NativeFredholm
