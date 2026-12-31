import KnotHolonomy.Dots.Development.SphereIntegration.TubeProductConeMetric

/-! Fresh reconstruction of the true-speed product cotangent formula.
All covectors act on the existing source tangent carrier. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Dots.Development.SingularAnalysis

/-- Actual longitude direction, with normal component zero. -/
def tubeSourceAngularVector (x : Source) : TangentSpace sourceModel x :=
  (DiagramReparametrization.angularDirection x.1, 0)

/-- Restriction of a genuine source covector to the unchanged normal plane. -/
def tubeSourceCovectorNormal (x : Source) (a : TangentSpace sourceModel x →L[ℝ] ℝ) :
    E2 →L[ℝ] ℝ := a.comp (ContinuousLinearMap.inr ℝ _ _)

theorem tubeSourceCovector_expansion (x : Source)
    (a : TangentSpace sourceModel x →L[ℝ] ℝ) (u : TangentSpace sourceModel x) :
    a u = a (tubeSourceAngularVector x) * tubeLongitudeForm x.1 u.1 +
      tubeSourceCovectorNormal x a u.2 := by
  have h := congrArg (fun w : TangentSpace (𝓡 1) x.1 => a (w, 0))
    (tubeLongitudeForm_expansion x.1 u.1)
  have he : ((tubeLongitudeForm x.1 u.1 • DiagramReparametrization.angularDirection x.1, 0) :
      TangentSpace sourceModel x) = tubeLongitudeForm x.1 u.1 • tubeSourceAngularVector x := by
    apply Prod.ext
    · rfl
    · change (0 : E2) = tubeLongitudeForm x.1 u.1 • (0 : E2)
      rw [smul_zero]
  rw [he, map_smul] at h
  calc
    a u = a (u.1, 0) + a (0, u.2) := by
      convert (map_add (M := TangentSpace sourceModel x) a (u.1, 0) (0, u.2)) using 1
      congr 1
      apply Prod.ext
      · exact (add_zero u.1).symm
      · exact (zero_add u.2).symm
    _ = _ := by
      rw [← h]
      change tubeLongitudeForm x.1 u.1 * a (tubeSourceAngularVector x) + a (0, u.2) = _
      rw [mul_comm]
      rfl

/-- Inverse pairing: the true longitudinal speed is squared in the denominator. -/
def tubeProductConeCometric (K : Representative) (nu : ℝ) (x : Source)
    (a b : TangentSpace sourceModel x →L[ℝ] ℝ) : ℝ :=
  a (tubeSourceAngularVector x) * b (tubeSourceAngularVector x) / tubeLongitudinalSpeed K x.1 ^ 2 +
    NormalCone.cometric nu x.2 (tubeSourceCovectorNormal x a) (tubeSourceCovectorNormal x b)

/-- The vector obtained by raising a covector in the actual product metric. -/
def tubeProductConeSharp (K : Representative) (nu : ℝ) (x : Source)
    (a : TangentSpace sourceModel x →L[ℝ] ℝ) : TangentSpace sourceModel x :=
  ((a (tubeSourceAngularVector x) / tubeLongitudinalSpeed K x.1 ^ 2) •
      DiagramReparametrization.angularDirection x.1,
    NormalCone.sharp nu x.2 (tubeSourceCovectorNormal x a))

theorem tubeProductConeTensor_sharp (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    {x : Source} (hx : x.2 ≠ 0) (a : TangentSpace sourceModel x →L[ℝ] ℝ)
    (u : TangentSpace sourceModel x) :
    tubeProductConeTensor K nu x (tubeProductConeSharp K nu x a) u = a u := by
  rw [tubeProductConeTensor_apply, tubeSourceCovector_expansion x a u]
  simp only [tubeProductConeSharp, map_smul, tubeLongitudeForm_angularDirection,
    smul_eq_mul, mul_one, NormalCone.metric_sharp hnu hx]
  have hs := (tubeLongitudinalSpeed_pos K x.1).ne'
  field_simp

/-- The explicit inverse pairing is evaluation on the genuinely raised vector. -/
theorem tubeProductConeCometric_eq_apply_sharp (K : Representative) (nu : ℝ) (x : Source)
    (a b : TangentSpace sourceModel x →L[ℝ] ℝ) :
    tubeProductConeCometric K nu x a b = a (tubeProductConeSharp K nu x b) := by
  rw [tubeSourceCovector_expansion]
  simp only [tubeProductConeCometric, tubeProductConeSharp, map_smul,
    tubeLongitudeForm_angularDirection, smul_eq_mul, mul_one,
    NormalCone.sharp, map_add, NormalCone.cometric]
  ring

end KnotHolonomy.Dots.Development.SphereIntegration
