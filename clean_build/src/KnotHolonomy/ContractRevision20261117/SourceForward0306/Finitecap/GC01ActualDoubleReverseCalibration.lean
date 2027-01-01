import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDoubleOverlapInverse
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

theorem actualDoubleOverlap_calibrated_reverse
    (T : OpenPartialHomeomorph ((Fin 3 → ℝ) × ℝ) ((Fin 3 → ℝ) × ℝ))
    (hT : ContDiffOn ℝ ∞ T T.source) (hS : ContDiffOn ℝ ∞ T.symm T.target)
    (a b : ((Fin 3 → ℝ) × ℝ) → ℝ)
    (ha : ∀ z, a z ^ 2 = 1) (hb : ∀ z, b z ^ 2 = 1)
    (hpos : ∀ z ∈ T.source, 0 < b (T z) * (fderiv ℝ (T : ((Fin 3 → ℝ) × ℝ) → ((Fin 3 → ℝ) × ℝ)) z).toLinearMap.det * a z)
    (y : (Fin 3 → ℝ) × ℝ) (hy : y ∈ T.target) :
    0 < a (T.symm y) * (fderiv ℝ (T.symm : ((Fin 3 → ℝ) × ℝ) → ((Fin 3 → ℝ) × ℝ)) y).toLinearMap.det * b y := by
  have hx := T.map_target hy
  have hi := T.right_inv hy
  have hd := actualDoubleOverlap_inverse_det T hT hS (T.symm y) hx
  have hp := hpos (T.symm y) hx
  rw [hi] at hd hp
  exact calibrated_inverse_positive _ _ _ _ (ha _) (hb _) hd hp

#print axioms actualDoubleOverlap_calibrated_reverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
