import KnotHolonomy.Dots.SharedGeometry
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Actual tangent-range transversality and the shared double-point determinant

The two actual source planes use the fixed standard ordered basis of E2.
The literal four columns span E4 exactly when their actual 4×4 determinant
is nonzero. No immersion/regularity or assumed frame independence is needed.
-/

noncomputable section
open Set Function
open scoped Manifold ContDiff EuclideanSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Geometry.DoublePointTransversality
open KnotHolonomy.Dots.SharedGeometry

/-- The actual ordered columns of two real tangent maps: first map, then second map. -/
def tangentMatrix (A B : E2 →L[ℝ] E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (![A (basis2 0), A (basis2 1), B (basis2 0), B (basis2 1)] : Fin 4 → E4) j i

/-- Every actual source vector is the sum of its two standard coordinate components. -/
theorem source_eq_coordinates (u : E2) : u = u 0 • basis2 0 + u 1 • basis2 1 := by
  ext i
  fin_cases i <;> simp [basis2]

/-- The literal real-linear expansion of an actual tangent map on an arbitrary source vector. -/
theorem tangentMap_apply_eq_coordinates (A : E2 →L[ℝ] E4) (u : E2) :
    A u = u 0 • A (basis2 0) + u 1 • A (basis2 1) := by
  calc
    A u = A (u 0 • basis2 0 + u 1 • basis2 1) := congrArg A (source_eq_coordinates u)
    _ = u 0 • A (basis2 0) + u 1 • A (basis2 1) := by
      simp only [map_add, map_smul]

/-- The literal four-column matrix acts by adding the two actual tangent-map values. -/
theorem tangentMatrix_mulVec (A B : E2 →L[ℝ] E4) (x : Fin 4 → ℝ) :
    (tangentMatrix A B).mulVec x =
      (A (WithLp.toLp 2 ![x 0, x 1]) + B (WithLp.toLp 2 ![x 2, x 3])).ofLp := by
  rw [tangentMap_apply_eq_coordinates A, tangentMap_apply_eq_coordinates B]
  funext i
  simp [tangentMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    mul_comm, add_assoc]

/-- Two-coordinate reassembly is literally the original actual Euclidean vector. -/
theorem source_from_coordinates (u : E2) : WithLp.toLp 2 ![u 0, u 1] = u := by
  ext i
  fin_cases i <;> rfl

/-- The two actual tangent ranges span E4 exactly when the literal matrix is surjective. -/
theorem tangentMatrix_surjective_iff (A B : E2 →L[ℝ] E4) :
    Surjective (tangentMatrix A B).mulVec ↔ A.range ⊔ B.range = ⊤ := by
  constructor
  · intro h
    apply top_unique
    intro z _
    obtain ⟨x, hx⟩ := h z.ofLp
    have he : A (WithLp.toLp 2 ![x 0, x 1]) +
        B (WithLp.toLp 2 ![x 2, x 3]) = z := by
      apply WithLp.ofLp_injective
      rw [← tangentMatrix_mulVec]
      exact hx
    exact Submodule.mem_sup.mpr
      ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, he⟩
  · intro h z
    have hz : WithLp.toLp 2 z ∈ A.range ⊔ B.range := by
      rw [h]
      trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hz
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨v, rfl⟩ := hb
    refine ⟨![u 0, u 1, v 0, v 1], ?_⟩
    rw [tangentMatrix_mulVec]
    simpa [source_from_coordinates] using congrArg WithLp.ofLp hab

/-- Genuine rank-four equivalence for the actual standard-coordinate matrix. -/
theorem tangentMatrix_det_ne_zero_iff (A B : E2 →L[ℝ] E4) :
    (tangentMatrix A B).det ≠ 0 ↔ A.range ⊔ B.range = ⊤ := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_surjective_iff_isUnit]
  exact tangentMatrix_surjective_iff A B

/-- The generic matrix is exactly the frozen actual double-point matrix on the two derivatives. -/
@[simp] theorem tangentMatrix_fderiv (f : E2 → E4) (p q : E2) :
    tangentMatrix (fderiv ℝ f p) (fderiv ℝ f q) = doublePointMatrix f p q := rfl

/-- Actual tangent-range transversality is equivalent to the nonzero shared determinant. -/
theorem doublePointDeterminant_ne_zero_iff (f : E2 → E4) (p q : E2) :
    doublePointDeterminant f p q ≠ 0 ↔
      (fderiv ℝ f p).range ⊔ (fderiv ℝ f q).range = ⊤ := by
  simpa only [tangentMatrix_fderiv, doublePointDeterminant] using
    tangentMatrix_det_ne_zero_iff (fderiv ℝ f p) (fderiv ℝ f q)

/-- The actual range-sum condition discharges the shared immersed-disk transversality field. -/
theorem doublePointDeterminant_ne_zero_of_range_sup_eq_top
    (f : E2 → E4) (p q : E2)
    (h : (fderiv ℝ f p).range ⊔ (fderiv ℝ f q).range = ⊤) :
    doublePointDeterminant f p q ≠ 0 :=
  (doublePointDeterminant_ne_zero_iff f p q).mpr h

end KnotHolonomy.Geometry.DoublePointTransversality