import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeAlgebra
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

noncomputable section
open Function MeasureTheory
open scoped BigOperators ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeRows
open OriginalASDRegularSourcePRO002HigherHodgeAlgebra

variable (ι : Type*) [Fintype ι]

abbrev Rows := EuclideanSpace ℝ (ι × Fin 4 × Fin 4)

def alternatingRowsLinear : Rows ι →ₗ[ℝ] Rows ι where
  toFun u := WithLp.toLp 2 (fun i => u i - u (i.1, i.2.2, i.2.1))
  map_add' := by
    intro u v
    ext i
    change (u i + v i) - (u (i.1, i.2.2, i.2.1) + v (i.1, i.2.2, i.2.1)) =
      (u i - u (i.1, i.2.2, i.2.1)) + (v i - v (i.1, i.2.2, i.2.1))
    ring
  map_smul' := by
    intro s u
    ext i
    change s * u i - s * u (i.1, i.2.2, i.2.1) =
      s * (u i - u (i.1, i.2.2, i.2.1))
    ring

def hodgeRowsLinear : Rows ι →ₗ[ℝ] Rows ι where
  toFun u := WithLp.toLp 2 (fun i => hodgeRow (fun j k => u (i.1, j, k)) i.2.1 i.2.2)
  map_add' := by
    intro u v
    ext i
    change hodgeRow (fun j k => u (i.1, j, k) + v (i.1, j, k)) i.2.1 i.2.2 = _
    simp only [hodgeRow, smul_add, Finset.sum_add_distrib]
    rfl
  map_smul' := by
    intro s u
    ext i
    change hodgeRow (fun j k => s * u (i.1, j, k)) i.2.1 i.2.2 =
      s * hodgeRow (fun j k => u (i.1, j, k)) i.2.1 i.2.2
    simp only [hodgeRow, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring

def alternatingRows : Rows ι →L[ℝ] Rows ι := (alternatingRowsLinear ι).toContinuousLinearMap

def hodgeRows : Rows ι →L[ℝ] Rows ι := (hodgeRowsLinear ι).toContinuousLinearMap

/-- A fixed finite array of prefix and coefficient slots retains the original
antisymmetrization and the original signed six-pair self-dual projection. -/
def selfdualAlternatingRows (s : ℝ) : Rows ι →L[ℝ] Rows ι :=
  (1 / 2 : ℝ) • (alternatingRows ι + s • (hodgeRows ι).comp (alternatingRows ι))

theorem selfdualAlternatingRows_value (s : ℝ) (u : Rows ι) (i : ι × Fin 4 × Fin 4) :
    selfdualAlternatingRows ι s u i = (1 / 2 : ℝ) *
      (antisymmetricRow (fun j k => u (i.1, j, k)) i.2.1 i.2.2 +
        s * hodgeRow (antisymmetricRow (fun j k => u (i.1, j, k))) i.2.1 i.2.2) := by
  rfl

theorem same_signed_rows_have_a_uniform_norm_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, (s = 1 ∨ s = -1) →
      ∀ u : Rows ι, ‖selfdualAlternatingRows ι s u‖ ≤ C * ‖u‖ := by
  let C := 1 + ‖selfdualAlternatingRows ι 1‖ + ‖selfdualAlternatingRows ι (-1)‖
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro s hs u
  have hbound : ‖selfdualAlternatingRows ι s‖ ≤ C := by
    rcases hs with rfl | rfl <;> dsimp [C] <;>
      linarith [norm_nonneg (selfdualAlternatingRows ι 1),
        norm_nonneg (selfdualAlternatingRows ι (-1))]
  exact ((selfdualAlternatingRows ι s).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right hbound (norm_nonneg u))

theorem same_signed_rows_preserve_aestronglyMeasurable
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : α → ℝ) (u : α → Rows ι)
    (hs : AEStronglyMeasurable s μ) (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun x => selfdualAlternatingRows ι (s x) (u x)) μ := by
  have ha := (alternatingRows ι).continuous.comp_aestronglyMeasurable hu
  have hh := ((hodgeRows ι).comp (alternatingRows ι)).continuous.comp_aestronglyMeasurable hu
  refine ((ha.add (hs.smul hh)).const_smul (1 / 2 : ℝ)).congr ?_
  filter_upwards [] with x
  rfl

theorem same_signed_rows_preserve_MemLp
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : ℝ≥0∞)
    (s : α → ℝ) (u : α → Rows ι)
    (hs : AEStronglyMeasurable s μ) (hSign : ∀ᵐ x ∂μ, s x = 1 ∨ s x = -1)
    (hu : MemLp u p μ) :
    MemLp (fun x => selfdualAlternatingRows ι (s x) (u x)) p μ := by
  obtain ⟨C, _hC, hBound⟩ := same_signed_rows_have_a_uniform_norm_bound ι
  apply hu.of_le_mul (same_signed_rows_preserve_aestronglyMeasurable ι μ s u hs hu.aestronglyMeasurable)
  filter_upwards [hSign] with x hx
  exact hBound (s x) hx (u x)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeRows
