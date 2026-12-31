import KnotHolonomy.Dots.Development.FlatCorrespondence.MatrixODEUniqueness
import KnotHolonomy.Dots.Development.FlatCorrespondence.MatrixVolterraEquation

/-!
# Actual closed-interval gluing for the fundamental matrix ODE

The two actual functions, their endpoint equality and their actual derivative
identities are glued. No global solution, subdivision-independence certificate,
or flatness assumption is introduced.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise
open Set Topology unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
namespace KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- The literal concatenation at a real time, retaining chronological values. -/
def matrixIntervalGlue (b : ℝ) (U V : ℝ → Matrix2) (t : ℝ) : Matrix2 :=
  if t ≤ b then U t else V t

/-- The concatenation agrees with its left piece, including the seam. -/
theorem matrixIntervalGlue_left (b : ℝ) (U V : ℝ → Matrix2) {t : ℝ} (ht : t ≤ b) :
    matrixIntervalGlue b U V t = U t := ite_eq_left ht

/-- Matching endpoints give literal agreement with the right piece at the seam. -/
theorem matrixIntervalGlue_right (b : ℝ) (U V : ℝ → Matrix2) (hmatch : U b = V b)
    {t : ℝ} (ht : b ≤ t) : matrixIntervalGlue b U V t = V t := by
  by_cases h : t ≤ b
  · have he : t = b := le_antisymm h ht
    simpa only [he, matrixIntervalGlue, ite_eq_left le_rfl] using hmatch
  · exact ite_eq_right h

/-- A genuine closed-interval matrix ODE glues across a matching endpoint.
Within-derivatives on both closed pieces yield the derivative at the seam. -/
theorem matrixIntervalGlue_hasDerivWithinAt (B U V : ℝ → Matrix2)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hU : ∀ t ∈ Icc a b, HasDerivWithinAt U (-(B t * U t)) (Icc a b) t)
    (hV : ∀ t ∈ Icc b c, HasDerivWithinAt V (-(B t * V t)) (Icc b c) t)
    (hmatch : U b = V b) {t : ℝ} (_ht : t ∈ Icc a c) :
    HasDerivWithinAt (matrixIntervalGlue b U V)
      (-(B t * matrixIntervalGlue b U V t)) (Icc a c) t := by
  have hl : HasDerivWithinAt (matrixIntervalGlue b U V)
      (-(B t * matrixIntervalGlue b U V t)) (Icc a b) t := by
    by_cases h : t ∈ Icc a b
    · rw [matrixIntervalGlue_left b U V h.2]
      exact (hU t h).congr_of_mem (fun s hs => matrixIntervalGlue_left b U V hs.2) h
    · exact HasFDerivWithinAt.of_notMem_closure (by simpa only [closure_Icc] using h)
  have hr : HasDerivWithinAt (matrixIntervalGlue b U V)
      (-(B t * matrixIntervalGlue b U V t)) (Icc b c) t := by
    by_cases h : t ∈ Icc b c
    · rw [matrixIntervalGlue_right b U V hmatch h.1]
      exact (hV t h).congr_of_mem (fun s hs => matrixIntervalGlue_right b U V hmatch hs.1) h
    · exact HasFDerivWithinAt.of_notMem_closure (by simpa only [closure_Icc] using h)
  have hu : Icc a b ∪ Icc b c = Icc a c := by
    ext s
    simp only [mem_union, mem_Icc]
    constructor
    · rintro (h | h)
      · exact ⟨h.1, h.2.trans hbc⟩
      · exact ⟨hab.trans h.1, h.2⟩
    · intro h
      by_cases hs : s ≤ b
      · exact Or.inl ⟨h.1, hs⟩
      · exact Or.inr ⟨le_of_lt (lt_of_not_ge hs), h.2⟩
  simpa only [hu] using hl.union hr

/-- Right multiplication propagates arbitrary initial data in the correct order. -/
theorem matrixODE_right_mul (B U : ℝ → Matrix2) (C : Matrix2) {S : Set ℝ} {t : ℝ}
    (hU : HasDerivWithinAt U (-(B t * U t)) S t) :
    HasDerivWithinAt (fun s => U s * C) (-(B t * (U t * C))) S t := by
  have h := matrix_hasDerivWithinAt_mul hU (hasDerivWithinAt_const t S C)
  convert h using 1; simp only [mul_zero, add_zero, neg_mul, mul_assoc]

end KnotHolonomy.Dots.Development.HolonomyPerturbation
