import OperatorSquare

noncomputable section

open Filter
open MeasureTheory
open Set
open scoped ContDiff

namespace Knot036.Chart

private theorem bin_inner_on {U : Set Plane} {f g : Plane → Fibre}
    (hf : TestIn U f) (hg : TestIn U g) :
    inner ℝ (bin f) (bin g) = ∫ z in U, inner ℝ (f z) (g z) := by
  calc
    _ = ∫ z, inner ℝ ((bin f) z) ((bin g) z) := L2.inner_def _ _
    _ = ∫ z, inner ℝ (f z) (g z) := by
      apply integral_congr_ae
      filter_upwards [hf.rep, hg.rep] with z hfz hgz
      exact congrArg₂ (inner ℝ) hfz hgz
    _ = ∫ z in U, inner ℝ (f z) (g z) := by
      rw [← setIntegral_univ (f := fun z : Plane => inner ℝ (f z) (g z))]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _) ?_
      intro z hz
      have hzero : g z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hz' => hz.2 (hg.2.2 hz'))
      rw [hzero, inner_zero_right]

private theorem opposite_test (U : Set Plane) (hu : IsOpen U)
    (A : FirstMatrix) (B : ZeroMatrix)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
    {g : Plane → Fibre} (hg : TestIn U g) :
    TestIn U (operate (oppA A) (oppB A B) g) :=
  hg.forward (oppA A) (oppB A B) hu (oppA_smooth A U hu hA) (oppB_smooth A B U hu hA hB)

variable (U : Set Plane) (hu : IsOpen U) (A : FirstMatrix) (B : ZeroMatrix)
  (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
  (f g : Plane → Fibre) (hf : TestIn U f) (hg : TestIn U g)

include hu hA hB hf hg in
theorem plane_green :
    inner ℝ (bin (operate A B f)) (bin g) =
      inner ℝ (bin f) (bin (operate (oppA A) (oppB A B) g)) := by
  calc
    _ = ∫ z in U, inner ℝ (operate A B f z) (g z) :=
      bin_inner_on (hf.forward A B hu hA hB) hg
    _ = ∫ z in U, inner ℝ (f z) (reverseOp A B g z) :=
      plane_adjoint A B f g U hu hA hB hf.1.contDiffOn hg.1 hg.2.1 hg.2.2
    _ = ∫ z in U, inner ℝ (f z) (operate (oppA A) (oppB A B) g z) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hu.measurableSet] with z hz
      exact congrArg (inner ℝ (f z)) (reverse_apply A B U hu hA g hg.1.contDiffOn z hz)
    _ = _ := (bin_inner_on hf (opposite_test U hu A B hA hB hg)).symm

include hu hA hB hf hg in
theorem square_primal :
    inner ℝ (bin (operate (oppA A) (oppB A B) (operate A B f))) (bin g) =
      inner ℝ (bin f) (bin (operate (oppA A) (oppB A B) (operate A B g))) := by
  let D := operate A B
  let T := operate (oppA A) (oppB A B)
  have hDf : TestIn U (D f) := hf.forward A B hu hA hB
  have hDg : TestIn U (D g) := hg.forward A B hu hA hB
  calc
    inner ℝ (bin (T (D f))) (bin g) = inner ℝ (bin g) (bin (T (D f))) :=
      real_inner_comm _ _
    _ = inner ℝ (bin (D g)) (bin (D f)) :=
      (plane_green U hu A B hA hB g (D f) hg hDf).symm
    _ = inner ℝ (bin (D f)) (bin (D g)) := real_inner_comm _ _
    _ = inner ℝ (bin f) (bin (T (D g))) := plane_green U hu A B hA hB f (D g) hf hDg

include hu hA hB hf hg in
theorem square_dual :
    inner ℝ (bin (operate A B (operate (oppA A) (oppB A B) f))) (bin g) =
      inner ℝ (bin f) (bin (operate A B (operate (oppA A) (oppB A B) g))) := by
  let D := operate A B
  let T := operate (oppA A) (oppB A B)
  have hTf : TestIn U (T f) := opposite_test U hu A B hA hB hf
  have hTg : TestIn U (T g) := opposite_test U hu A B hA hB hg
  calc
    inner ℝ (bin (D (T f))) (bin g) = inner ℝ (bin (T f)) (bin (T g)) :=
      plane_green U hu A B hA hB (T f) g hTf hg
    _ = inner ℝ (bin (T g)) (bin (T f)) := real_inner_comm _ _
    _ = inner ℝ (bin (D (T g))) (bin f) :=
      (plane_green U hu A B hA hB (T g) f hTg hf).symm
    _ = inner ℝ (bin f) (bin (D (T g))) := real_inner_comm _ _

#print axioms plane_green
#print axioms square_primal
#print axioms square_dual

end Knot036.Chart
