import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverRotations
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertGauge

/-! Full-SU2 deck isotropy and the genuine tangent-plus-color laws for lifted
normal fields and covectors. These are map/differential identities, before any
covering atlas or Sobolev extension theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.SU2Characters
open NormalCone SU2HilbertTrace

/-- The actual full-SU2 inverse-gauge character of a normal rotation. -/
def deckGauge (ell : ℕ) (c : Circle) : SU2 := circleDiagonalHom ((c^ell)⁻¹)

theorem deckGauge_one (ell : ℕ) : deckGauge ell 1 = 1 := by simp [deckGauge]

theorem deckGauge_mul (ell : ℕ) (c d : Circle) : deckGauge ell (c*d) = deckGauge ell c * deckGauge ell d := by
  unfold deckGauge
  rw [← map_mul]
  congr 1
  rw [mul_pow, mul_inv_rev, mul_comm]

/-- A degree-n deck rotation has genuinely periodic full-SU2 action, not merely adjoint periodicity. -/
theorem deckGauge_pow (n ell : ℕ) (c : Circle) (hc : c^n = 1) : deckGauge ell c ^ n = 1 := by
  rw [deckGauge, ← map_pow]
  have he : ((c^ell)⁻¹)^n = ((c^n)^ell)⁻¹ := by
    simp only [inv_pow, ← pow_mul]
    rw [Nat.mul_comm ell n]
  rw [he, hc]
  simp

/-- Actual gauge equivariance at each punctured normal point. -/
theorem killingGauge_rotation (ell : ℕ) (c : Circle) {z : E2} (hz : z ≠ 0) :
    killingGauge ell (normalRotation c z) = deckGauge ell c * killingGauge ell z := by
  unfold killingGauge deckGauge
  rw [← map_mul]
  congr 1
  rw [normalPhase_rotation c hz, mul_pow, mul_inv_rev, mul_comm]

/-- Literal gauge-adjusted pullback of a physical Hilbert color field. -/
def liftedColor (n ell : ℕ) (f : E2 → HilbertSU2) (z : E2) : HilbertSU2 :=
  gaugeLinear (killingGauge ell z) (f (coverMap n z))

/-- Actual physical trace norm is preserved pointwise by the full-SU2 color action. -/
theorem liftedColor_norm (n ell : ℕ) (f : E2 → HilbertSU2) (z : E2) :
    ‖liftedColor n ell f z‖ = ‖f (coverMap n z)‖ := gauge_norm _ _

theorem liftedColor_deck (n ell : ℕ) (c : Circle) (hc : c^n = 1)
    (f : E2 → HilbertSU2) {z : E2} (hz : z ≠ 0) :
    liftedColor n ell f (normalRotation c z) = gaugeLinear (deckGauge ell c) (liftedColor n ell f z) := by
  rw [liftedColor, killingGauge_rotation ell c hz, coverMap_deck n c hc, gaugeLinear_mul]
  rfl

/-- Genuine pulled-back physical covector with the actual cover differential and full gauge action. -/
def liftedCovector (n ell : ℕ) (a : E2 → E2 →L[ℝ] HilbertSU2) (z : E2) : E2 →L[ℝ] HilbertSU2 :=
  (gaugeIsometry (killingGauge ell z)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((a (coverMap n z)).comp (fderiv ℝ (coverMap n) z))

/-- Both tangent and color actions occur in the actual covector deck law. -/
theorem liftedCovector_deck (n ell : ℕ) (c : Circle) (hc : c^n = 1)
    (a : E2 → E2 →L[ℝ] HilbertSU2) {z : E2} (hz : z ≠ 0) (u : E2) :
    liftedCovector n ell a (normalRotation c z) (normalRotation c u) =
      gaugeLinear (deckGauge ell c) (liftedCovector n ell a z u) := by
  change gaugeLinear (killingGauge ell (normalRotation c z))
    (a (coverMap n (normalRotation c z))
      (fderiv ℝ (coverMap n) (normalRotation c z) (normalRotation c u))) = _
  rw [killingGauge_rotation ell c hz, coverMap_deck n c hc, coverMap_fderiv_deck n c hc hz,
    gaugeLinear_mul]
  rfl

end KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
