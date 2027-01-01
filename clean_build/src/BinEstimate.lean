import LocalPair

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


variable {U V : Set Plane} {f g : Plane → Fibre}

theorem TestIn.enlarge (h : TestIn V f) (hs : V ⊆ U) : TestIn U f :=
  ⟨h.1,h.2.1,h.2.2.trans hs⟩

theorem TestIn.pair_read (hf : TestIn U f) (hg : TestIn V g) :
    inner ℝ (bin f) (bin g) = ∫ z, inner ℝ (f z) (g z) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.rep,hg.rep] with z hz hz'
  rw [hz,hz']

theorem TestIn.pair_bound (hf : TestIn U f) (hg : TestIn V g)
    (C D : ℝ) (hC : 0 ≤ C) (hb : ∀ z, ‖f z‖ ≤ C) (hd : (∫ z, ‖g z‖) ≤ D) :
    |inner ℝ (bin f) (bin g)| ≤ C*D := by
  have hi : Integrable (fun z => ‖g z‖) volume :=
    (hg.1.continuous.integrable_of_hasCompactSupport hg.2.1).norm
  rw [hf.pair_read hg, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ z, C * ‖g z‖ := norm_integral_le_of_norm_le (hi.const_mul C) (by
      exact Eventually.of_forall fun z =>
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)))
    _ ≤ C*D := by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left hd hC

def adjointField (T : ZeroMatrix) : ZeroMatrix := fun z => (T z).adjoint

theorem adjoint_smooth (T : ZeroMatrix) (ht : ContDiffOn ℝ ∞ T U) :
    ContDiffOn ℝ ∞ (adjointField T) U := by
  let J : (Fibre →L[ℝ] Fibre) ≃ₗᵢ[ℝ] Fibre →L[ℝ] Fibre := ContinuousLinearMap.adjoint
  exact J.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn ht

theorem TestIn.transfer_inner (hf : TestIn U f) (hg : TestIn V g)
    (T : ZeroMatrix) (ha : TestIn U (fun z => adjointField T z (f z)))
    (hb : TestIn V (fun z => T z (g z))) :
    inner ℝ (bin (fun z => T z (g z))) (bin f) =
      inner ℝ (bin g) (bin (fun z => adjointField T z (f z))) := by
  rw [hb.pair_read hf,hg.pair_read ha]
  exact integral_congr_ae (Eventually.of_forall fun z =>
    (ContinuousLinearMap.adjoint_inner_right (T z) (g z) (f z)).symm)

#print axioms TestIn.enlarge
#print axioms TestIn.pair_read
#print axioms TestIn.pair_bound
#print axioms adjointField
#print axioms adjoint_smooth
#print axioms TestIn.transfer_inner
end Knot036.Chart
end
