import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupSphereRegularity
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! # The actual rank-one Hermitian projector and its fixed-vector equations -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

/-- Entries are [[1+t,a-i b],[a+i b,1-t]]/2 for the actual sphere s=(a,b,t). -/
def blowupProjector (s : BlowupSphere) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![(1 + (blowupHeight s : ℂ)) / 2, star (blowupComplex s) / 2],
    ![blowupComplex s / 2, (1 - (blowupHeight s : ℂ)) / 2]]

theorem blowupProjector_hermitian (s : BlowupSphere) : (blowupProjector s).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [blowupProjector]

theorem blowupProjector_trace (s : BlowupSphere) : Matrix.trace (blowupProjector s) = 1 := by
  simp [Matrix.trace, blowupProjector, Fin.sum_univ_two]
  ring

theorem blowupComplex_mul_star (s : BlowupSphere) :
    blowupComplex s * star (blowupComplex s) + (blowupHeight s : ℂ) ^ 2 = 1 := by
  rw [show star (blowupComplex s) = conj (blowupComplex s) from rfl, Complex.mul_conj]
  exact_mod_cast blowupSphere_relation s

/-- The displayed matrix really is a Hermitian projection; this is not a field assumption. -/
theorem blowupProjector_idempotent (s : BlowupSphere) : blowupProjector s * blowupProjector s = blowupProjector s := by
  have h := blowupComplex_mul_star s
  rw [Complex.star_def] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, blowupProjector]
  · linear_combination h / 4
  · ring
  · ring
  · linear_combination h / 4

/-- Fixed vectors are exactly the two actual complex line equations. -/
theorem blowupProjector_fix_iff (s : BlowupSphere) (z : ℂ × ℂ) :
    (blowupProjector s).mulVec ![z.1, z.2] = ![z.1, z.2] ↔
      (1 - (blowupHeight s : ℂ)) * z.1 = star (blowupComplex s) * z.2 ∧
      (1 + (blowupHeight s : ℂ)) * z.2 = blowupComplex s * z.1 := by
  simp only [Complex.star_def]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, blowupProjector] at h0 h1
    constructor
    · linear_combination -2 * h0
    · linear_combination -2 * h1
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, blowupProjector]
    · linear_combination -h0 / 2
    · linear_combination -h1 / 2

/-- The literal closed-subset predicate defining the local blow-up. -/
def localBlowupSet : Set ((ℂ × ℂ) × BlowupSphere) :=
  {w | (blowupProjector w.2).mulVec ![w.1.1, w.1.2] = ![w.1.1, w.1.2]}

/-- The actual model has the existing subtype topology from complex two-space times S². -/
abbrev LocalBlowup := localBlowupSet

/-- The actual blowdown is projection to the original complex pair. -/
def localBlowdown (x : LocalBlowup) : ℂ × ℂ := x.val.1

theorem localBlowup_mem_iff (w : (ℂ × ℂ) × BlowupSphere) : w ∈ localBlowupSet ↔
    (1 - (blowupHeight w.2 : ℂ)) * w.1.1 = star (blowupComplex w.2) * w.1.2 ∧
    (1 + (blowupHeight w.2 : ℂ)) * w.1.2 = blowupComplex w.2 * w.1.1 :=
  blowupProjector_fix_iff w.2 w.1

end KnotHolonomy.Dots.Development.ImmersedCobordism
