import KnotHolonomy.ContractRevision20261020.PositiveWeightTwoFormFrames
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCross
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace Knot036.Bands

open scoped BigOperators
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false

/-- The complementary cone rows contribute the same squared norms as the time rows. -/
theorem anti_dual_rows {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : V [⋀^Fin 2]→L[ℝ] W) (e : Fin 4 → V) (σ : ℝ) (hs : |σ| = 1)
    (h : ∀ i : Fin 3,
      F ![e 0,e i.succ] + σ • F ![e (coneHodgeFirst i).succ,e (coneHodgeSecond i).succ] = 0) :
    ∑ i, ∑ j, ‖F ![e i, e j]‖ ^ 2 = 4 * ∑ i : Fin 3, ‖F ![e 0, e i.succ]‖ ^ 2 := by
  let electric : Fin 3 → W := fun i => F ![e 0,e i.succ]
  let spatial : Fin 3 → W := fun i =>
    F ![e (coneHodgeFirst i).succ,e (coneHodgeSecond i).succ]
  have hNorm (i : Fin 3) : ‖spatial i‖ = ‖electric i‖ := by
    have hRow : electric i + σ • spatial i = 0 := h i
    have hNeg : electric i = -(σ • spatial i) := by
      simpa using congrArg (fun w : W => w - σ • spatial i) hRow
    symm
    rw [hNeg, norm_neg, norm_smul, Real.norm_eq_abs, hs, one_mul]
  have hFront (i : Fin 3) :
      actualTwoFormFrameCoefficient F e (Fin.castAdd 3 i) = electric i := by
    fin_cases i <;> rfl
  have hBack (i : Fin 3) :
      actualTwoFormFrameCoefficient F e (Fin.natAdd 3 i) = spatial i := by
    fin_cases i <;> rfl
  have hSplit :
      (∑ k : Fin 6, ‖actualTwoFormFrameCoefficient F e k‖ ^ 2) =
        (∑ i : Fin 3, ‖electric i‖ ^ 2) + ∑ i : Fin 3, ‖spatial i‖ ^ 2 := by
    simpa only [hFront, hBack] using
      (Fin.sum_univ_add (a := 3) (b := 3)
        (fun k => ‖actualTwoFormFrameCoefficient F e k‖ ^ 2))
  rw [actualTwoForm_ordered_norm_sq F e, hSplit]
  simp only [hNorm]
  change 2 * ((∑ i : Fin 3, ‖electric i‖ ^ 2) + ∑ i : Fin 3, ‖electric i‖ ^ 2) =
    4 * (∑ i : Fin 3, ‖electric i‖ ^ 2)
  ring

#print axioms anti_dual_rows

end Knot036.Bands
