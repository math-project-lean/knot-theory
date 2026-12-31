import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCoveredCartesianRows
import KnotHolonomy.Dots.Development.SingularAnalysis.ExtendedDeckAction

/-! Exact positive-divergence/curl covariance of the literal four-row algebra
under the actual orientation-preserving normal form rotation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open SU2HilbertTrace SU2OneForm

/-- Simultaneously rotate the actual derivative directions and pull back the
form slots. The constant/longitude slot and positive orientation are retained. -/
theorem cartesianRowVector_normalRotation (c : Circle) (d : Fin 3 → RealForm) :
    cartesianRowVector (fun i =>
      ![normalFormRotation c⁻¹ (d 0),
        normalFormRotation c⁻¹ ((c : ℂ).re • d 1 + (c : ℂ).im • d 2),
        normalFormRotation c⁻¹ (-(c : ℂ).im • d 1 + (c : ℂ).re • d 2)] i) =
      normalFormRotation c⁻¹ (cartesianRowVector (fun i j => d i j)) := by
  have hs : (c : ℂ).re^2 + (c : ℂ).im^2 = 1 := by
    have h : Complex.normSq (c : ℂ)=1 := by simp
    simpa only [Complex.normSq_apply,← pow_two] using h
  apply PiLp.ext
  intro j
  fin_cases j
  all_goals simp [cartesianRowVector,normalFormRotation]
  · calc
      _ = d 0 1 + ((c : ℂ).re^2+(c : ℂ).im^2) • (d 1 2+d 2 3) := by module
      _ = _ := by rw [hs,one_smul]; abel
  · calc
      _ = ((c : ℂ).re^2+(c : ℂ).im^2) • (d 1 3-d 2 2) := by module
      _ = _ := by rw [hs,one_smul]
  · module
  · module

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
