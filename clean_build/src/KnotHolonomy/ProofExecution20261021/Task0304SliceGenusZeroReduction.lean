import KnotHolonomy.ProofContracts20261013.ClassicalGenus
import Mathlib.Tactic.NormNum

/-!
Logical reduction for the original broad slice-witness domain of 03.04.
These equivalences isolate the remaining geometric obstruction; they do not
produce a genus-zero exclusion or an all-surface signature bound.
-/

noncomputable section
set_option autoImplicit false
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304SliceGenusZeroReduction

open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.ProofContracts20261013.Classical

/-- The original broad classical slice domain, with no genus-zero witness. -/
def NoClassicalSliceGenusZeroGoal : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    ∀ w : ClassicalSliceWitness.{u} (targetKnot m),
      ¬ HasClassicalGenus w.surface.core 0

/-- For natural handle genus, excluding zero is precisely the original lower goal. -/
theorem no_classical_slice_genus_zero_iff_all_slice_genus_lower :
    NoClassicalSliceGenusZeroGoal.{u} ↔ AllSliceGenusLowerGoal.{u} := by
  constructor
  · intro h m h2 w g hg
    cases g with
    | zero => exact False.elim (h m h2 w hg)
    | succ g => exact Nat.succ_le_succ (Nat.zero_le g)
  · intro h m h2 w hg
    have hbad : 1 ≤ (0 : ℕ) := h m h2 w 0 hg
    norm_num at hbad

/-- Under the same actual-surface signature computation, the original all-slice
signature bound is equivalent to genus-zero exclusion on the same broad domain. -/
theorem all_slice_signature_bound_iff_no_classical_slice_genus_zero
    (hsig : ActualSurfaceOrdinarySignatureGoal) :
    AllSliceSignatureBoundGoal.{u} ↔ NoClassicalSliceGenusZeroGoal.{u} := by
  constructor
  · intro h m h2 w hg
    have hm : 0 < m := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) h2
    have hbad := h m hm h2 w 0 hg
    rw [hsig m hm h2] at hbad
    norm_num at hbad
  · intro h m hm h2 w g hg
    have hgen : 1 ≤ g :=
      no_classical_slice_genus_zero_iff_all_slice_genus_lower.mp h m h2 w g hg
    have hgenZ : (1 : ℤ) ≤ (g : ℤ) := Int.ofNat_le.mpr hgen
    rw [hsig m hm h2]
    calc
      |(-2 : ℤ)| = 2 := by norm_num
      _ ≤ 2 * (g : ℤ) := by
        have hmul := mul_le_mul_of_nonneg_left hgenZ (by norm_num : (0 : ℤ) ≤ 2)
        simpa only [mul_one] using hmul

end KnotHolonomy.ProofExecution20261021.Task0304SliceGenusZeroReduction
