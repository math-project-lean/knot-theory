import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

noncomputable section
set_option autoImplicit false

open Set Manifold
open scoped Manifold Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)
  {P : ℝ × M → M}
  (hP : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ P (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)))

include hP in
/-- Each closed-interval time slice is smooth, including both endpoints. -/
theorem homotopySlice_contMDiff (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ContMDiff I I ∞ (fun p => P (t, p)) := by
  rw [← contMDiffOn_univ]
  exact hP.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    (fun _ _ => ⟨ht, mem_univ _⟩)

include hP in
/-- The derivative of the actual time slice is the spatial restriction of
the derivative within the genuine time cylinder. -/
theorem homotopySlice_mfderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (p : M) :
    mfderiv I I (fun y => P (t, y)) p =
      (mfderivWithin (𝓘(ℝ, ℝ).prod I) I P
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) (t, p)).comp
        (ContinuousLinearMap.inr ℝ ℝ (TangentSpace I p)) := by
  have hD := mfderivWithin_comp (f := fun y : M => (t, y)) (g := P)
    (s := (univ : Set M)) (u := Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) p
    ((hP (t, p) ⟨ht, mem_univ p⟩).mdifferentiableWithinAt (by simp))
    ((mdifferentiableAt_const.prodMk mdifferentiableAt_id).mdifferentiableWithinAt)
    (fun _ _ => ⟨ht, mem_univ _⟩) (uniqueMDiffWithinAt_univ I)
  rw [mfderivWithin_univ, mfderivWithin_univ, mfderiv_prod_right] at hD
  exact hD

#print axioms homotopySlice_contMDiff
#print axioms homotopySlice_mfderiv

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
