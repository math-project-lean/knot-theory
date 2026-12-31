import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval

/-!
# One coefficient derivative in the compact-time supremum norm

Pointwise parameter derivatives and actual continuity of their continuous-path
family give an actual Banach-space derivative. The proof supplies the uniform
remainder estimate by the mean-value theorem on a genuine nearby ball. This is
the compact-time calculus step for the radial linear matrix ODE, not a flow theorem.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Topology Metric Filter Asymptotics unitInterval
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous time family of actual linear parameter derivatives, curried as a linear map. -/
def continuousTimeDerivativeLinear (D : C(I, E →L[ℝ] F)) : E →ₗ[ℝ] C(I, F) where
  toFun v := ⟨fun t => D t v, D.continuous.clm_apply continuous_const⟩
  map_add' u v := by
    apply ContinuousMap.ext
    intro t
    exact map_add (D t) u v
  map_smul' r v := by
    apply ContinuousMap.ext
    intro t
    exact map_smul (D t) r v

/-- The derivative family has its genuine bounded continuous-linear realization. -/
def continuousTimeDerivative (D : C(I, E →L[ℝ] F)) : E →L[ℝ] C(I, F) :=
  (continuousTimeDerivativeLinear D).mkContinuous ‖D‖ (by
    intro v
    apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg D) (norm_nonneg v))).mpr
    intro t
    exact ((D t).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (D.norm_coe_le_norm t) (norm_nonneg v)))

@[simp] theorem continuousTimeDerivative_apply (D : C(I, E →L[ℝ] F)) (v : E) (t : I) :
    continuousTimeDerivative D v t = D t v := rfl

/-- The actual uniform-in-time first parameter derivative, proved from a genuine
continuous derivative family and pointwise actual parameter derivatives on an open set. -/
theorem hasFDerivAt_continuousTimeFamily (f : E → C(I, F)) (D : E → C(I, E →L[ℝ] F))
    {S : Set E} (hS : IsOpen S)
    (hderiv : ∀ y ∈ S, ∀ t : I, HasFDerivAt (fun z => f z t) (D y t) y)
    {x : E} (hx : x ∈ S) (hD : ContinuousAt D x) :
    HasFDerivAt f (continuousTimeDerivative (D x)) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hdsub : ContinuousAt (fun y : E => D y - D x) x :=
    hD.sub (continuousAt_const (y := D x))
  have hnorm : ContinuousAt (fun y : E => ‖D y - D x‖) x :=
    (continuous_norm (E := C(I, E →L[ℝ] F))).continuousAt.comp hdsub
  have hzero : ‖D x - D x‖ < ε := by
    rw [sub_self]
    change dist (0 : C(I, E →L[ℝ] F)) 0 < ε
    simpa only [dist_self] using hε
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ S ∧ ‖D y - D x‖ < ε := by
    filter_upwards [hS.mem_nhds hx,
      hnorm.eventually_lt (continuousAt_const (y := ε)) hzero] with y hy hd
    exact ⟨hy, hd⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  filter_upwards [ball_mem_nhds x hr] with y hy
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg (y - x)))).mpr
  intro t
  have hbound (z : E) (hz : z ∈ ball x r) : ‖D z t - D x t‖ ≤ ε := by
    have hnorm := (D z - D x).norm_coe_le_norm t
    exact hnorm.trans (hball z hz).2.le
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (hderiv z (hball z hz).1 t).hasFDerivWithinAt)
    hbound (convex_ball x r) (mem_ball_self hr) hy

end KnotHolonomy.Dots.Development.FlatCorrespondence
