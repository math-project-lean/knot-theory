import KnotHolonomy.Dots.Development.SphereIntegration.TubeLongitudeForm
import KnotHolonomy.Dots.Development.SingularAnalysis.NormalConeDuality
import KnotHolonomy.Dots.Development.SingularAnalysis.NormalConeCover

/-! The product-cone tensor on the actual framed tube source, retaining the
actual knot speed and actual point-dependent longitudinal tangent space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Module Manifold Bundle
open scoped InnerProductSpace Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Dots.Development.SingularAnalysis

/-- Actual longitudinal source covector, followed by the first tangent projection. -/
def tubeSourceLongitudeForm (x : Source) : TangentSpace sourceModel x →L[ℝ] ℝ :=
  (tubeLongitudeForm x.1).comp (ContinuousLinearMap.fst ℝ _ _)

/-- Genuine conversion of the normal model tangent to the original Euclidean normal plane. -/
def tubeSourceNormalVelocity (x : Source) : TangentSpace sourceModel x →L[ℝ] E2 :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.2).toContinuousLinearMap.comp
    (ContinuousLinearMap.snd ℝ _ _)

/-- True-speed longitudinal product with the sealed normal-cone bilinear tensor. -/
def tubeProductConeTensor (K : Representative) (nu : ℝ) (x : Source) :
    TangentSpace sourceModel x →L[ℝ] TangentSpace sourceModel x →L[ℝ] ℝ :=
  (tubeLongitudinalSpeed K x.1 ^ 2) •
    (tubeSourceLongitudeForm x).smulRight (tubeSourceLongitudeForm x) +
      (((NormalCone.radialForm x.2).comp (tubeSourceNormalVelocity x)).smulRight
        ((NormalCone.radialForm x.2).comp (tubeSourceNormalVelocity x)) +
      ((NormalCone.coneAngularForm nu x.2).comp (tubeSourceNormalVelocity x)).smulRight
        ((NormalCone.coneAngularForm nu x.2).comp (tubeSourceNormalVelocity x)))

/-- Formula on genuine source tangent vectors, without a tangent norm change. -/
theorem tubeProductConeTensor_apply (K : Representative) (nu : ℝ) (x : Source)
    (u v : TangentSpace sourceModel x) :
    tubeProductConeTensor K nu x u v =
      tubeLongitudinalSpeed K x.1 ^ 2 * tubeLongitudeForm x.1 u.1 * tubeLongitudeForm x.1 v.1 +
        NormalCone.metric nu x.2 u.2 v.2 := by
  change tubeLongitudinalSpeed K x.1 ^ 2 *
    (tubeLongitudeForm x.1 u.1 * tubeLongitudeForm x.1 v.1) + NormalCone.metric nu x.2 u.2 v.2 = _
  ring

theorem tubeProductConeTensor_symmetric (K : Representative) (nu : ℝ) (x : Source)
    (u v : TangentSpace sourceModel x) :
    tubeProductConeTensor K nu x u v = tubeProductConeTensor K nu x v u := by
  simp only [tubeProductConeTensor_apply, NormalCone.metric]
  ring

/-- Exactly speed(s)^2 ds^2 + the normal-cone pairing in the actual angular frame. -/
theorem tubeProductConeTensor_angular (K : Representative) (nu : ℝ) (x : Source)
    (a b : ℝ) (u v : E2) :
    tubeProductConeTensor K nu x
      (a • DiagramReparametrization.angularDirection x.1, u)
      (b • DiagramReparametrization.angularDirection x.1, v) =
      tubeLongitudinalSpeed K x.1 ^ 2 * a * b + NormalCone.metric nu x.2 u v := by
  simp only [tubeProductConeTensor_apply, map_smul, tubeLongitudeForm_angularDirection,
    smul_eq_mul, mul_one]

theorem tubeProductConeTensor_self_nonneg (K : Representative) (nu : ℝ) (x : Source)
    (u : TangentSpace sourceModel x) : 0 ≤ tubeProductConeTensor K nu x u u := by
  rw [tubeProductConeTensor_apply]
  have hn := NormalCone.metric_self_nonneg nu x.2 u.2
  have hs := sq_nonneg (tubeLongitudinalSpeed K x.1 * tubeLongitudeForm x.1 u.1)
  nlinarith

/-- Strict positivity is derived from the true nonzero speed and both actual
source tangent projections, not assumed as a certificate. -/
theorem tubeProductConeTensor_self_pos (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    {x : Source} (hx : x.2 ≠ 0) (u : TangentSpace sourceModel x) (hu : u ≠ 0) :
    0 < tubeProductConeTensor K nu x u u := by
  have hnonneg := tubeProductConeTensor_self_nonneg K nu x u
  apply lt_of_le_of_ne hnonneg
  intro he
  have he' := he.symm
  rw [tubeProductConeTensor_apply] at he'
  have hn := NormalCone.metric_self_nonneg nu x.2 u.2
  have hs := tubeLongitudinalSpeed_pos K x.1
  have hl : tubeLongitudeForm x.1 u.1 = 0 := by
    have hh : tubeLongitudinalSpeed K x.1 ^ 2 * (tubeLongitudeForm x.1 u.1) ^ 2 = 0 := by
      have hm := mul_nonneg (sq_nonneg (tubeLongitudinalSpeed K x.1))
        (sq_nonneg (tubeLongitudeForm x.1 u.1))
      nlinarith
    have hz := (mul_eq_zero.mp hh).resolve_left (pow_ne_zero 2 hs.ne')
    exact (sq_eq_zero_iff).mp hz
  have hn0 : NormalCone.metric nu x.2 u.2 u.2 = 0 := by simpa only [hl, mul_zero, zero_add] using he'
  apply hu
  exact Prod.ext ((tubeLongitudeForm_eq_zero_iff x.1 u.1).mp hl)
    ((NormalCone.metric_self_eq_zero_iff hnu hx u.2).mp hn0)

/-- Genuine finite-cover pullback of the true-speed product coefficients. The
longitudinal speed is unchanged because the map acts only in the normal plane. -/
theorem tubeProductConeTensor_cover_pullback (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (s : Circle) {z : E2} (hz : z ≠ 0) (a b : ℝ) (u v : E2) :
    tubeProductConeTensor K (n : ℝ) (s, NormalCone.coverMap n z)
      (a • DiagramReparametrization.angularDirection s, fderiv ℝ (NormalCone.coverMap n) z u)
      (b • DiagramReparametrization.angularDirection s, fderiv ℝ (NormalCone.coverMap n) z v) =
      tubeLongitudinalSpeed K s ^ 2 * a * b + ⟪u, v⟫_ℝ := by
  rw [tubeProductConeTensor_angular, NormalCone.coverMap_metric_pullback hn hz]

end KnotHolonomy.Dots.Development.SphereIntegration
