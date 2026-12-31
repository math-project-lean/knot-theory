import KnotHolonomy.Dots.Development.ImmersedCobordism.TautologicalLineBundle
import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupComplexCoordinates

/-! # Physical Hermitian metric and actual smooth unit frames

The physical metric is the sum of the two complex squared norms, agreeing with
the fixed E4 radius. It is not the default maximum norm on the product carrier.
-/
noncomputable section
open Set Function
open scoped ComplexConjugate ContDiff
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def physicalHermitian (v w : ℂ × ℂ) : ℂ := star v.1 * w.1 + star v.2 * w.2

theorem physicalHermitian_conjugate (v w : ℂ × ℂ) :
    star (physicalHermitian v w) = physicalHermitian w v := by
  simp only [physicalHermitian, star_add, star_mul, star_star]

theorem physicalHermitian_self (v : ℂ × ℂ) :
    physicalHermitian v v = ((‖complexFour v‖ ^ 2 : ℝ) : ℂ) := by
  rw [complexFour_norm_sq, Complex.ofReal_add]
  simp only [physicalHermitian, Complex.normSq_eq_conj_mul_self, Complex.star_def]

theorem physicalHermitian_self_pos (v : ℂ × ℂ) (hv : v ≠ 0) :
    0 < (physicalHermitian v v).re := by
  rw [physicalHermitian_self, Complex.ofReal_re]
  exact sq_pos_of_pos (norm_pos_iff.mpr (fun h => hv (complexFour.injective (h.trans (map_zero complexFour).symm))))

def tautologicalHermitian (s : BlowupSphere) (v w : tautologicalFiber s) : ℂ :=
  physicalHermitian v.val w.val

def tautologicalFrameScale (z : ℂ) : ℝ := (Real.sqrt (1 + Complex.normSq z))⁻¹

theorem tautologicalFrameScale_pos (z : ℂ) : 0 < tautologicalFrameScale z :=
  inv_pos.mpr (Real.sqrt_pos.mpr (sphere_chart_denominator_pos z))

theorem tautologicalFrameScale_sq (z : ℂ) :
    tautologicalFrameScale z ^ 2 * (1 + Complex.normSq z) = 1 := by
  unfold tautologicalFrameScale
  rw [inv_pow, Real.sq_sqrt (sphere_chart_denominator_pos z).le]
  exact inv_mul_cancel₀ (sphere_chart_denominator_pos z).ne'

theorem tautologicalFrameScale_smooth : ContDiff ℝ ∞ tautologicalFrameScale := by
  exact ((contDiff_const.add complex_normSq_smooth).sqrt
    (fun z => (sphere_chart_denominator_pos z).ne')).inv
      (fun z => (Real.sqrt_pos.mpr (sphere_chart_denominator_pos z)).ne')

def tautologicalNorthUnitValue (z : ℂ) : ℂ × ℂ :=
  (tautologicalFrameScale z, (tautologicalFrameScale z : ℂ) * z)

def tautologicalSouthUnitValue (z : ℂ) : ℂ × ℂ :=
  (z * (tautologicalFrameScale z : ℂ), tautologicalFrameScale z)

theorem tautologicalNorthUnitValue_mem (z : ℂ) :
    tautologicalNorthUnitValue z ∈ tautologicalFiber (northSphere z) :=
  (mem_tautologicalFiber_iff _ _).mpr (northGraph_mem z (tautologicalFrameScale z))

theorem tautologicalSouthUnitValue_mem (z : ℂ) :
    tautologicalSouthUnitValue z ∈ tautologicalFiber (southSphere z) :=
  (mem_tautologicalFiber_iff _ _).mpr (southGraph_mem z (tautologicalFrameScale z))

theorem tautologicalNorthUnitValue_norm (z : ℂ) :
    ‖complexFour (tautologicalNorthUnitValue z)‖ ^ 2 = 1 := by
  rw [complexFour_norm_sq]
  simp only [tautologicalNorthUnitValue, Complex.normSq_mul, Complex.normSq_ofReal]
  nlinarith [tautologicalFrameScale_sq z]

theorem tautologicalSouthUnitValue_norm (z : ℂ) :
    ‖complexFour (tautologicalSouthUnitValue z)‖ ^ 2 = 1 := by
  rw [complexFour_norm_sq]
  simp only [tautologicalSouthUnitValue, Complex.normSq_mul, Complex.normSq_ofReal]
  nlinarith [tautologicalFrameScale_sq z]

theorem tautologicalNorthUnitValue_smooth : ContDiff ℝ ∞ tautologicalNorthUnitValue := by
  have ha := Complex.ofRealCLM.contDiff.comp tautologicalFrameScale_smooth
  exact ha.prodMk (ha.mul contDiff_id)

theorem tautologicalSouthUnitValue_smooth : ContDiff ℝ ∞ tautologicalSouthUnitValue := by
  have ha := Complex.ofRealCLM.contDiff.comp tautologicalFrameScale_smooth
  exact (contDiff_id.mul ha).prodMk ha

end KnotHolonomy.Dots.Development.ImmersedCobordism
