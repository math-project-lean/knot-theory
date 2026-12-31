import KnotHolonomy.Dots.Development.SphereIntegration.TubeConeJacobian

/-! Exact radial-cone image of an actual tube ball, with one complete
half-open angular period. No omitted longitudinal fiber is discarded. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Module Manifold MeasureTheory
open scoped InnerProductSpace Manifold ContDiff Pointwise ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood

/-- Actual sphere-valued image of the open normal disk of radius R. -/
def tubeBallImage (K : Representative) (R : ℝ) : Set S3 := tubeMap K '' radialDomain R

theorem tubeBallImage_isOpen (K : Representative) {R : ℝ} (hR : R ≤ tubeRadius K) :
    IsOpen (tubeBallImage K R) := by
  have hs : radialDomain R ⊆ (tubularHomeomorph K).source := by
    intro x hx
    exact lt_of_lt_of_le hx hR
  exact (tubularHomeomorph K).isOpen_image_of_subset_source (radialDomain_isOpen R) hs

/-- Literal radius, angle and Euclidean-normal coordinate assembly. -/
def tubeConeJoin (rho theta : ℝ) (v : E2) : R4 := ![rho, theta, v 0, v 1]

@[simp] theorem tubeNormalCoordinates_join (rho theta : ℝ) (v : E2) :
    tubeNormalCoordinates (tubeConeJoin rho theta v) = v := by
  ext i
  fin_cases i <;> simp [tubeConeJoin]

@[simp] theorem tubeCone_join (K : Representative) (rho theta : ℝ) (v : E2) :
    tubeCone K (tubeConeJoin rho theta v) = rho • ambientTube K (Circle.exp theta, v) := by
  simp only [tubeCone, radialPart_apply, tubeSourceCoordinates_apply,
    tubeNormalCoordinates_join, tubeRealParameter]
  rfl

/-- The cone image is exactly the full native unit radial sector over the
actual tube ball, including the entire longitudinal circle. -/
theorem tubeCone_image_sector (K : Representative) (R : ℝ) :
    tubeCone K '' tubeConeSlab R = Ioo (0 : ℝ) 1 • (((↑) : S3 → E4) '' tubeBallImage K R) := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y 0, hy.1, (tubeMap K (Circle.exp (y 1), tubeNormalCoordinates y) : E4), ?_, rfl⟩
    exact ⟨tubeMap K (Circle.exp (y 1), tubeNormalCoordinates y),
      ⟨(Circle.exp (y 1), tubeNormalCoordinates y), hy.2.2, rfl⟩, rfl⟩
  · rintro ⟨rho, hrho, z, ⟨p, ⟨⟨s, v⟩, hv, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨theta, htheta, he⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ s)
    refine ⟨tubeConeJoin rho theta v, ?_, ?_⟩
    · change (tubeConeJoin rho theta v) 0 ∈ Ioo (0 : ℝ) 1 ∧
        (tubeConeJoin rho theta v) 1 ∈ Ioc (-Real.pi) Real.pi ∧
        ‖tubeNormalCoordinates (tubeConeJoin rho theta v)‖ < R
      rw [tubeNormalCoordinates_join]
      exact ⟨hrho, htheta, hv⟩
    · rw [tubeCone_join, he]
      rfl

/-- The only radial normalization exceptional point is ambient zero, already
proved volume-null; no angular fiber is omitted. -/
theorem tubeCone_image_ae_sector (K : Representative) (R : ℝ) :
    tubeCone K '' tubeConeSlab R =ᵐ[(volume : Measure E4)]
      radialDirection ⁻¹' tubeBallImage K R ∩ Metric.ball (0 : E4) 1 := by
  rw [tubeCone_image_sector, ← radialSector_eq]
  exact sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton (0 : E4)))

end KnotHolonomy.Dots.Development.SphereIntegration
