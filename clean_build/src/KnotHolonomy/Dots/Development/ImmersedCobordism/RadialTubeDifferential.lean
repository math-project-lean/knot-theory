import KnotHolonomy.Dots.Development.ImmersedCobordism.NeatChartBridge
import KnotHolonomy.Family.KnotTubeMap

/-! # Actual radial thickening of the smooth normal tube, and its invertible differential -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal InnerProductSpace
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame hiding E4
open KnotHolonomy.Family.KnotNormalTwoFrame hiding E2
open KnotHolonomy.Family.KnotTubeMap

/-- Actual angular coordinates in the normalized knot tube. -/
def angularTube (K : Representative) (z : Circle) (v : ℝ × E2) : E4 :=
  ambientTube K (z * Circle.exp v.1, v.2)

theorem angularTube_contDiff (K : Representative) (z : Circle) :
    ContDiff ℝ ∞ (angularTube K z) := by
  exact ((ambientTube_contMDiff K).comp
    ((contMDiff_const.mul (contMDiff_circleExp.comp contDiff_fst.contMDiff)).prodMk
      contDiff_snd.contMDiff)).contDiff

@[simp] theorem angularTube_zero (K : Representative) (z : Circle) :
    angularTube K z 0 = ambientPosition K z := by simp [angularTube]

/-- The actual angular and normal partial derivatives assemble to the actual full derivative. -/
theorem angularTube_fderiv_zero (K : Representative) (z : Circle) (v : ℝ × E2) :
    fderiv ℝ (angularTube K z) 0 v = v.1 • angularTangent K z + normalDirections K z v.2 := by
  have hdiff := ((angularTube_contDiff K z).differentiable (by simp) (0 : ℝ × E2)).hasFDerivAt
  have hleft := (hdiff.comp (0 : ℝ) (ContinuousLinearMap.inl ℝ ℝ E2).hasFDerivAt).fderiv
  have hright := (hdiff.comp (0 : E2) (ContinuousLinearMap.inr ℝ ℝ E2).hasFDerivAt).fderiv
  change fderiv ℝ (fun t : ℝ => angularTube K z (t, 0)) 0 =
    (fderiv ℝ (angularTube K z) 0).comp (ContinuousLinearMap.inl ℝ ℝ E2) at hleft
  change fderiv ℝ (fun w : E2 => angularTube K z (0, w)) 0 =
    (fderiv ℝ (angularTube K z) 0).comp (ContinuousLinearMap.inr ℝ ℝ E2) at hright
  have hsplit : fderiv ℝ (angularTube K z) 0 v =
      fderiv ℝ (fun t : ℝ => angularTube K z (t, 0)) 0 v.1 +
      fderiv ℝ (fun w : E2 => angularTube K z (0, w)) 0 v.2 := by
    rw [hleft, hright]
    change fderiv ℝ (angularTube K z) 0 v =
      fderiv ℝ (angularTube K z) 0 (v.1, 0) + fderiv ℝ (angularTube K z) 0 (0, v.2)
    rw [← map_add]
    simp
  rw [hsplit]
  have hfirst : (fun t : ℝ => angularTube K z (t, (0 : E2))) =
      (fun t : ℝ => ambientPosition K (z * Circle.exp t)) := by
    funext t
    exact ambientTube_zero K _
  have hsecond : (fun w : E2 => angularTube K z (0, w)) =
      (fun w : E2 => ambientTube K (z, w)) := by simp [angularTube]
  rw [hfirst, hsecond, fderiv_eq_smul_deriv,
    (ambientTube_hasFDerivAt_fiber_zero K z).fderiv]
  rfl

/-- The actual radial-angular-normal parameterization. The radial variable is
not a norm on a product space; its image is always measured in Euclidean E4. -/
def radialTube (K : Representative) (z : Circle) (a ε : ℝ)
    (v : ℝ × (ℝ × E2)) : E4 := (a + ε * v.1) • angularTube K z v.2

theorem radialTube_contDiff (K : Representative) (z : Circle) (a ε : ℝ) :
    ContDiff ℝ ∞ (radialTube K z a ε) := by
  exact (contDiff_const.add (contDiff_const.mul contDiff_fst)).smul
    ((angularTube_contDiff K z).comp contDiff_snd)

@[simp] theorem radialTube_zero (K : Representative) (z : Circle) (a ε : ℝ) :
    radialTube K z a ε 0 = a • ambientPosition K z := by simp [radialTube]

/-- Exact Euclidean radius of the actual thickened tube. -/
theorem radialTube_norm (K : Representative) (z : Circle) (a ε : ℝ)
    (v : ℝ × (ℝ × E2)) : ‖radialTube K z a ε v‖ = |a + ε * v.1| := by
  rw [radialTube, norm_smul, angularTube, ambientTube_norm, mul_one, Real.norm_eq_abs]

theorem radialTube_fderiv_zero (K : Representative) (z : Circle) (a ε : ℝ)
    (v : ℝ × (ℝ × E2)) :
    fderiv ℝ (radialTube K z a ε) 0 v =
      (ε * v.1) • ambientPosition K z +
        a • (v.2.1 • angularTangent K z + normalDirections K z v.2.2) := by
  have hf : HasFDerivAt (fun w : ℝ × (ℝ × E2) => a + ε * w.1)
      (ε • ContinuousLinearMap.fst ℝ ℝ (ℝ × E2)) 0 := by
    simpa using ((ContinuousLinearMap.fst ℝ ℝ (ℝ × E2)).hasFDerivAt.const_mul ε).const_add a
  have hg := ((angularTube_contDiff K z).differentiable (by simp) 0).hasFDerivAt.comp
    (0 : ℝ × (ℝ × E2)) (ContinuousLinearMap.snd ℝ ℝ (ℝ × E2)).hasFDerivAt
  have hh := hf.smul hg
  have he := congrArg (fun L : (ℝ × (ℝ × E2)) →L[ℝ] E4 => L v) hh.fderiv
  change fderiv ℝ (radialTube K z a ε) 0 v =
    (a + ε * 0) • (fderiv ℝ (angularTube K z) 0 v.2) +
      (ε * v.1) • angularTube K z 0 at he
  simpa only [mul_zero, add_zero, angularTube_zero, angularTube_fderiv_zero, add_comm] using he


/-- The actual differential is injective by the established orthogonal
position/tangent/normal decomposition. -/
theorem radialTube_fderiv_zero_injective (K : Representative) (z : Circle)
    {a ε : ℝ} (ha : a ≠ 0) (hε : ε ≠ 0) :
    Injective (fderiv ℝ (radialTube K z a ε) 0) := by
  suffices ∀ v, fderiv ℝ (radialTube K z a ε) 0 v = 0 → v = 0 by
    intro v w h
    apply sub_eq_zero.mp
    apply this (v - w)
    rw [map_sub, h, sub_self]
  intro v hv
  rw [radialTube_fderiv_zero] at hv
  obtain ⟨hp, ht⟩ := (normalPlane_mem_iff K z _).mp (normalDirections_mem K z v.2.2)
  have hrad := congrArg (fun w : E4 => ⟪ambientPosition K z, w⟫_ℝ) hv
  simp only [inner_add_right, inner_smul_right, ambientPosition_inner_self,
    inner_position_tangent, hp, mul_zero, add_zero, mul_one, inner_zero_right] at hrad
  have hv1 : v.1 = 0 := (mul_eq_zero.mp hrad).resolve_left hε
  have htan := congrArg (fun w : E4 => ⟪angularTangent K z, w⟫_ℝ) hv
  simp only [inner_add_right, inner_smul_right, inner_tangent_position,
    ht, mul_zero, add_zero, zero_add, inner_zero_right] at htan
  have hv21 : v.2.1 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp htan).resolve_left ha)).resolve_right
      (inner_self_ne_zero.mpr (angularTangent_ne_zero K z))
  have hv22 : v.2.2 = 0 := by
    apply (normalDirections K z).injective
    have hn : a • normalDirections K z v.2.2 = 0 := by
      simpa only [hv1, hv21, mul_zero, zero_smul, zero_add] using hv
    simpa only [map_zero] using (smul_eq_zero.mp hn).resolve_left ha
  exact Prod.ext hv1 (Prod.ext hv21 hv22)

end KnotHolonomy.Dots.Development.ImmersedCobordism
