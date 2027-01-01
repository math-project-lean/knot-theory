import PatchTrace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian


namespace GaussianAtlas
variable {U : Set Plane} {R : Plane → Frame4} {b : Plane → ℝ}
  {A a : FirstMatrix} {B c : ZeroMatrix} (r : GaussianAtlas U R b A B)

def pointCoefficient (y : Plane) (m : ℕ) : ℝ :=
  diagonalCoeff (columnsOf r.p y) m - diagonalCoeff (columnsOf r.q y) m

theorem point_weight (m : ℕ) :
    Integrable (fun y => diagWeight R b y * r.pointCoefficient y m) volume ∧
    (∫ y, diagWeight R b y * r.pointCoefficient y m) = r.coeff m := by
  have hi := diag_integrable r.win r.p r.p_continuous m
  have hj := diag_integrable r.win r.q r.q_continuous m
  simp only [pointCoefficient,mul_sub]
  exact ⟨hi.sub hj,integral_sub hi hj⟩

theorem relative_value (r₀ : GaussianAtlas U R b a c) (m : ℕ)
    (E ρ : Plane → ℝ) (w : ℝ)
    (hρ : ∀ y ∈ U, w * volumeFactor (R y) = ρ y)
    (hE : ∀ y ∈ tsupport b, r.pointCoefficient y m - r₀.pointCoefficient y m = 8 * E y) :
    w * r.coeff m - w * r₀.coeff m = 8 * ∫ y in U, b y ^ 2 * (ρ y * E y) := by
  obtain ⟨hr,er⟩ := r.point_weight m
  obtain ⟨hr₀,er₀⟩ := r₀.point_weight m
  have he : ∫ y in U, b y ^ 2 * (ρ y * E y) = ∫ y, b y ^ 2 * (ρ y * E y) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hb : b y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (r.win.inU (r.win.inV h)))
    simp [hb]
  rw [he,← er,← er₀,← mul_sub,← integral_sub hr hr₀,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  by_cases hy : y ∈ tsupport b
  · rw [← mul_sub,hE y hy,← hρ y (r.win.inU (r.win.inV hy))]
    unfold diagWeight
    ring
  · simp [diagWeight,image_eq_zero_of_notMem_tsupport hy]

theorem point_solved (y : Plane) :
    matrixSolved (affineJet (oppA A) (oppB A B) A B R y).correct
      ((4 * Real.pi) ^ 2)⁻¹ (columnsOf r.p y) ∧
    matrixSolved (affineJet A B (oppA A) (oppB A B) R y).correct
      ((4 * Real.pi) ^ 2)⁻¹ (columnsOf r.q y) :=
  ⟨columns_solved r.p y _ (fun k => r.p_solved k y),
   columns_solved r.q y _ (fun k => r.q_solved k y)⟩

end GaussianAtlas

#print axioms GaussianAtlas.pointCoefficient
#print axioms GaussianAtlas.point_weight
#print axioms GaussianAtlas.relative_value
#print axioms GaussianAtlas.point_solved
end Knot036.Chart
end
