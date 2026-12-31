import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupSphereCoordinates

/-! # Genuine inverse sphere-coordinate formulas on both pole complements -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

/-- Height and complex equatorial coordinate determine an actual sphere point. -/
theorem blowupSphere_ext {s t : BlowupSphere}
    (hc : blowupComplex s = blowupComplex t) (hh : blowupHeight s = blowupHeight t) : s = t := by
  apply Subtype.ext
  ext i
  fin_cases i
  · simpa [blowupComplex] using congrArg Complex.re hc
  · simpa [blowupComplex] using congrArg Complex.im hc
  · exact hh

theorem northSlope_normSq (s : BlowupSphere) :
    Complex.normSq (northSlope s) = Complex.normSq (blowupComplex s) / (1 + blowupHeight s) ^ 2 := by
  rw [northSlope, Complex.normSq_div, Complex.normSq_ofReal, pow_two]

theorem northSlope_denominator (s : BlowupSphere) (ht : blowupHeight s ≠ -1) :
    1 + Complex.normSq (northSlope s) = 2 / (1 + blowupHeight s) := by
  have ht' : 1 + blowupHeight s ≠ 0 := by intro h; apply ht; linarith
  rw [northSlope_normSq]
  field_simp [ht']
  nlinarith [blowupSphere_relation s]

theorem northSlope_scale (s : BlowupSphere) (ht : blowupHeight s ≠ -1) :
    2 / (1 + Complex.normSq (northSlope s)) = 1 + blowupHeight s := by
  rw [northSlope_denominator s ht]
  field_simp

/-- The actual inverse formula recovers every point away from the south pole. -/
theorem northSphere_northSlope (s : BlowupSphere) (ht : blowupHeight s ≠ -1) :
    northSphere (northSlope s) = s := by
  apply blowupSphere_ext
  · rw [northSphere_complex, northSlope_scale s ht, northSlope]
    have ht' : ((1 + blowupHeight s : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show (1 : ℝ) + blowupHeight s ≠ 0 by intro h; apply ht; linarith)
    field_simp
  · have h := northSphere_one_add_height (northSlope s)
    rw [northSlope_scale s ht] at h
    linarith

/-- The half-turn (a,b,t)↦(a,-b,-t); the minus sign on b is essential. -/
def sphereFlipVector (v : BlowupE3) : BlowupE3 := WithLp.toLp 2 ![v 0, -v 1, -v 2]

theorem sphereFlipVector_norm (v : BlowupE3) : ‖sphereFlipVector v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_three]
  change (v 0)^2 + (-v 1)^2 + (-v 2)^2 = (v 0)^2 + (v 1)^2 + (v 2)^2
  ring

def sphereFlip (s : BlowupSphere) : BlowupSphere :=
  ⟨sphereFlipVector s.val, mem_sphere_zero_iff_norm.mpr
    ((sphereFlipVector_norm s.val).trans (mem_sphere_zero_iff_norm.mp s.property))⟩

@[simp] theorem sphereFlip_height (s : BlowupSphere) : blowupHeight (sphereFlip s) = -blowupHeight s := rfl

@[simp] theorem sphereFlip_complex (s : BlowupSphere) :
    blowupComplex (sphereFlip s) = star (blowupComplex s) := by
  apply Complex.ext <;> simp [blowupComplex, sphereFlip, sphereFlipVector]

@[simp] theorem sphereFlip_involutive (s : BlowupSphere) : sphereFlip (sphereFlip s) = s := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [sphereFlip, sphereFlipVector]

/-- The second chart has the stated negative imaginary sphere coordinate. -/
def southSphere (z : ℂ) : BlowupSphere := sphereFlip (northSphere z)

def southSlope (s : BlowupSphere) : ℂ := northSlope (sphereFlip s)

theorem southSphere_coordinates (z : ℂ) :
    (southSphere z).val = WithLp.toLp 2 ![2 * z.re / (1 + Complex.normSq z),
      -(2 * z.im / (1 + Complex.normSq z)), (Complex.normSq z - 1) / (1 + Complex.normSq z)] := by
  ext i
  fin_cases i <;> simp [southSphere, sphereFlip, sphereFlipVector, northSphere, northSphereVector]
  ring

theorem southSlope_formula (s : BlowupSphere) :
    southSlope s = star (blowupComplex s) / (1 - blowupHeight s : ℝ) := by
  simp [southSlope, northSlope, sub_eq_add_neg]

@[simp] theorem southSlope_southSphere (z : ℂ) : southSlope (southSphere z) = z := by
  simp [southSlope, southSphere]

theorem southSphere_southSlope (s : BlowupSphere) (ht : blowupHeight s ≠ 1) :
    southSphere (southSlope s) = s := by
  unfold southSphere southSlope
  rw [northSphere_northSlope]
  · exact sphereFlip_involutive s
  · rw [sphereFlip_height]
    intro h
    apply ht
    linarith

theorem southSphere_height_ne_one (z : ℂ) : blowupHeight (southSphere z) ≠ 1 := by
  change -blowupHeight (northSphere z) ≠ 1
  intro h
  exact northSphere_height_ne_neg_one z (by linarith)

end KnotHolonomy.Dots.Development.ImmersedCobordism
