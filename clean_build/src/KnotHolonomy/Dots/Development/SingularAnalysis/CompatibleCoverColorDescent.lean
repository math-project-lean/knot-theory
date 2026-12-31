import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverFibers
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverDeckGauge

/-! Actual pointwise descent of full-SU2 deck-equivariant color fields. The
algebra takes place on the punctured plane; no regularity at the axis is inferred. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function
namespace KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.SharedGeometry
open ReferenceConnection NormalCone SU2HilbertTrace

/-- An explicit global right-inverse selector using the actual radius and complex argument.
Its cut is only a choice of representatives; global smoothness is not asserted. -/
def coverSection (n : ℕ) (y : E2) : E2 :=
  polarPoint (‖y‖, (normalComplexCLM y).arg / (n : ℝ))

theorem coverSection_norm (n : ℕ) (y : E2) : ‖coverSection n y‖ = ‖y‖ := by
  rw [coverSection, polarPoint_norm, abs_norm]

/-- The explicit selector is a literal right inverse of the actual nonzero-degree map. -/
theorem coverSection_covers {n : ℕ} (hn : n ≠ 0) (y : E2) :
    coverMap n (coverSection n y) = y := by
  by_cases hy : y = 0
  · subst y
    simp [coverSection, polarPoint, coverMap]
  · rw [coverSection, coverMap_polarPoint n (norm_pos_iff.mpr hy)]
    have he : angleCover (n : ℝ) (‖y‖, (normalComplexCLM y).arg / (n : ℝ)) =
        (‖y‖, (normalComplexCLM y).arg) := by
      apply Prod.ext
      · rfl
      · change (n : ℝ)*((normalComplexCLM y).arg/(n : ℝ)) = _
        field_simp
    rw [coveredPolar, he, polarPoint_norm_arg]

/-- The actual full-SU2 equivariance required of a regular-cover color field off the axis. -/
def PuncturedDeckEquivariant (n ell : ℕ) (F : E2 → HilbertSU2) : Prop :=
  ∀ (c : Circle), c^n=1 → ∀ z : E2, z ≠ 0 →
    F (normalRotation c z) = gaugeLinear (deckGauge ell c) (F z)

/-- Every actual lifted base field has this exact punctured equivariance. -/
theorem liftedColor_equivariant (n ell : ℕ) (f : E2 → HilbertSU2) :
    PuncturedDeckEquivariant n ell (liftedColor n ell f) :=
  fun c hc _ hz => liftedColor_deck n ell c hc f hz

/-- Descent through the actual chosen fiber representative and inverse full-SU2 color action. -/
def descentColor (n ell : ℕ) (F : E2 → HilbertSU2) (y : E2) : HilbertSU2 :=
  gaugeLinear ((killingGauge ell (coverSection n y))⁻¹) (F (coverSection n y))

/-- Descending an actual lifted field recovers the original field literally. -/
theorem descentColor_liftedColor {n : ℕ} (hn : n ≠ 0) (ell : ℕ) (f : E2 → HilbertSU2) :
    descentColor n ell (liftedColor n ell f) = f := by
  funext y
  rw [descentColor, liftedColor, coverSection_covers hn y, ← gaugeLinear_mul,
    inv_mul_cancel, gaugeLinear_one]

/-- An actual punctured-equivariant cover field is recovered by lifting its descent. -/
theorem liftedColor_descentColor {n : ℕ} (hn : n ≠ 0) (ell : ℕ) (F : E2 → HilbertSU2)
    (hF : PuncturedDeckEquivariant n ell F) {z : E2} (hz : z ≠ 0) :
    liftedColor n ell (descentColor n ell F) z = F z := by
  let w := coverSection n (coverMap n z)
  have hcovers : coverMap n w = coverMap n z := coverSection_covers hn _
  obtain ⟨c,hc,hw⟩ := (coverMap_fiber_iff n hz w).mp hcovers
  change gaugeLinear (killingGauge ell z) (gaugeLinear ((killingGauge ell w)⁻¹) (F w)) = F z
  rw [hw, hF c hc z hz, killingGauge_rotation ell c hz,
    ← gaugeLinear_mul, ← gaugeLinear_mul]
  simp [mul_inv_rev]

/-- Descent is independent of the chosen sheet at every actual punctured fiber. -/
theorem descentColor_sheet_independent {n : ℕ} (hn : n ≠ 0) (ell : ℕ)
    (F : E2 → HilbertSU2) (hF : PuncturedDeckEquivariant n ell F)
    {y z : E2} (hz : z ≠ 0) (hcovers : coverMap n z = y) :
    descentColor n ell F y = gaugeLinear ((killingGauge ell z)⁻¹) (F z) := by
  have h := liftedColor_descentColor hn ell F hF hz
  change gaugeLinear (killingGauge ell z) (descentColor n ell F (coverMap n z)) = F z at h
  rw [hcovers] at h
  have hi := congrArg (gaugeLinear ((killingGauge ell z)⁻¹)) h
  rw [← gaugeLinear_mul, inv_mul_cancel, gaugeLinear_one] at hi
  exact hi

end KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
