import Mathlib.MeasureTheory.Function.Jacobian
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG09965
abbrev Coord (d : ℕ) := EuclideanSpace ℝ (Fin d)
def criticalSet {d : ℕ} (f : Coord d → Coord d) (U : Set (Coord d)) :=
  {x | x ∈ U ∧ (fderiv ℝ f x).det = 0}
/-- Proven determinant-image-measure theorem, not a Sard hypothesis. The
ambient derivative is restricted to the actual critical subset. -/
theorem critical_image_null {d : ℕ} (f : Coord d → Coord d) (U : Set (Coord d))
    (hf : ∀ x ∈ U, DifferentiableAt ℝ f x) :
    volume (f '' criticalSet f U) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
  · intro x hx
    exact (hf x hx.1).hasFDerivAt.hasFDerivWithinAt
  · intro x hx
    exact hx.2
/-- Actual C1 coordinate-map receiver on an open domain. -/
theorem c1_critical_image_null {d : ℕ} (f : Coord d → Coord d) (U : Set (Coord d))
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    volume (f '' criticalSet f U) = 0 := by
  apply critical_image_null f U
  intro x hx
  exact (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
/-- A single arbitrarily small parameter regular for every map of the
actual finite family; no injectivity or pre-existing regular value assumed. -/
theorem finite_small_regular {d : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → Coord d → Coord d) (U : ι → Set (Coord d))
    (hf : ∀ j x, x ∈ U j → DifferentiableAt ℝ (f j) x)
    (c : Coord d) (ε : ℝ) (hε : 0<ε) :
    ∃ y ∈ Metric.ball c ε, ∀ j x, x ∈ U j → f j x = y → (fderiv ℝ (f j) x).det ≠ 0 := by
  let bad : Set (Coord d) := ⋃ j, f j '' criticalSet (f j) (U j)
  have hz : volume bad = 0 := by
    apply measure_iUnion_null
    intro j
    exact critical_image_null (f j) (U j) (hf j)
  have hn : ¬ Metric.ball c ε ⊆ bad := by
    intro hs
    have hm : volume (Metric.ball c ε) ≤ volume bad := measure_mono hs
    rw [hz] at hm
    exact (Metric.measure_ball_pos volume c hε).not_ge hm
  rcases Set.not_subset.mp hn with ⟨y,hy,hn⟩
  refine ⟨y,hy,?_⟩
  intro j x hx hxy hdet
  apply hn
  exact mem_iUnion.mpr ⟨j, x, ⟨hx,hdet⟩, hxy⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG09965
