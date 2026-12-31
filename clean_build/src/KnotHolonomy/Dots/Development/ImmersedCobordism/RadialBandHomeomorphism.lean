import KnotHolonomy.Dots.Development.ImmersedCobordism.RadialChartOrientation
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Topology.MetricSpace.Thickening

/-! # Genuine radial-band homeomorphisms with explicit inverses -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual band of vectors whose distance from the given center is in J. -/
def radialBand (p : E) (J : Set ℝ) : Set E := {y | dist y p ∈ J}

/-- The literal radial-band parameterization and the literal normalization inverse.
Only positivity of the actual radii is required. -/
def radialBandHomeomorph (p : E) (J : Set ℝ) (hJ : ∀ r ∈ J, 0 < r) :
    ((Metric.sphere (0 : E) 1) × J) ≃ₜ radialBand p J where
  toFun w := ⟨p + (w.2 : ℝ) • (w.1 : E), by
    change dist (p + (w.2 : ℝ) • (w.1 : E)) p ∈ J
    simp [dist_eq_norm, norm_smul, abs_of_pos (hJ _ w.2.property),
      mem_sphere_zero_iff_norm.mp w.1.property]⟩
  invFun y :=
    (⟨(dist (y : E) p)⁻¹ • ((y : E) - p), by
      have hp : 0 < dist (y : E) p := hJ _ y.property
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_pos hp, ← dist_eq_norm, inv_mul_cancel₀ hp.ne']⟩,
      ⟨dist (y : E) p, y.property⟩)
  left_inv w := by
    have hr := hJ _ w.2.property
    have hn : dist (p + (w.2 : ℝ) • (w.1 : E)) p = (w.2 : ℝ) := by
      simp [dist_eq_norm, norm_smul, abs_of_pos hr, mem_sphere_zero_iff_norm.mp w.1.property]
    apply Prod.ext
    · apply Subtype.ext
      simp only [hn, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    · apply Subtype.ext
      exact hn
  right_inv y := by
    have hp := hJ _ y.property
    apply Subtype.ext
    simp only [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
    abel
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.add ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst))
  continuous_invFun := by
    have hd : Continuous (fun y : radialBand p J => dist (y : E) p) := continuous_subtype_val.dist continuous_const
    have hi : Continuous (fun y : radialBand p J => (dist (y : E) p)⁻¹ • ((y : E) - p)) :=
      (hd.inv₀ (fun y => (hJ _ y.property).ne')).smul (continuous_subtype_val.sub continuous_const)
    exact (hi.subtype_mk _).prodMk (hd.subtype_mk _)

@[simp] theorem radialBandHomeomorph_apply (p : E) (J : Set ℝ) (hJ : ∀ r ∈ J, 0 < r)
    (w : (Metric.sphere (0 : E) 1) × J) :
    (radialBandHomeomorph p J hJ w : E) = p + (w.2 : ℝ) • (w.1 : E) := rfl

@[simp] theorem radialBandHomeomorph_symm_radius (p : E) (J : Set ℝ) (hJ : ∀ r ∈ J, 0 < r)
    (y : radialBand p J) :
    ((radialBandHomeomorph p J hJ).symm y).2.val = dist (y : E) p := rfl

@[simp] theorem radialBandHomeomorph_symm_direction (p : E) (J : Set ℝ) (hJ : ∀ r ∈ J, 0 < r)
    (y : radialBand p J) :
    (((radialBandHomeomorph p J hJ).symm y).1 : E) = (dist (y : E) p)⁻¹ • ((y : E) - p) := rfl

/-- Literal half-open collar time, including the boundary time zero. -/
abbrev CollarTime (δ : ℝ) := Ico (0 : ℝ) δ

/-- Inward outer collar time is a decreasing affine change of positive radius. -/
def outerCollarRadius (δ : ℝ) : CollarTime δ ≃ₜ Ioc (1 - δ) 1 where
  toFun t := ⟨1 - (t : ℝ), by constructor <;> linarith [t.property.1, t.property.2]⟩
  invFun r := ⟨1 - (r : ℝ), by constructor <;> linarith [r.property.1, r.property.2]⟩
  left_inv t := by apply Subtype.ext; dsimp; ring
  right_inv r := by apply Subtype.ext; dsimp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Retained inner collar time is an increasing affine change of radius. -/
def innerCollarRadius (r δ : ℝ) : CollarTime δ ≃ₜ Ico r (r + δ) where
  toFun t := ⟨r + (t : ℝ), by constructor <;> linarith [t.property.1, t.property.2]⟩
  invFun a := ⟨(a : ℝ) - r, by constructor <;> linarith [a.property.1, a.property.2]⟩
  left_inv t := by apply Subtype.ext; dsimp; ring
  right_inv a := by apply Subtype.ext; dsimp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end KnotHolonomy.Dots.Development.ImmersedCobordism
