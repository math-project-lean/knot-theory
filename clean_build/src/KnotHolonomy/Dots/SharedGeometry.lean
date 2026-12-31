import KnotHolonomy.Family.KnotBoundaryTorus
import KnotHolonomy.Unknotting.SphereChart
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Set.Card

/-!
# Shared actual collared immersed-disk geometry for the Dots handoff

The boundary is the existing actual smooth knot representative in the actual
unit three-sphere. A disk is modeled by a globally smooth Euclidean extension,
regular on the closed unit two-disk, with the literal radial boundary collar.
This is an extension model, not a bundled manifold-with-boundary theory.

The domain basis is the ordered real/imaginary basis `(e0,e1)`. The ambient
orientation is the ordered standard basis `(e0,e1,e2,e3)` of real four-space.
Double points are counted as actual image points, once per image. Swapping the
two oriented two-plane blocks has positive sign. All structure fields below
are geometric regularity conditions, not analytic or invariant conclusions.
-/

noncomputable section
open Set Function
open scoped Manifold ContDiff EuclideanSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E4 := KnotHolonomy.Unknotting.SphereChart.E4

/-- The actual closed unit two-disk in its standard oriented Euclidean coordinates. -/
def closedD2 : Set E2 := Metric.closedBall (0 : E2) 1

/-- The actual interior of the unit two-disk. -/
def interiorD2 : Set E2 := Metric.ball (0 : E2) 1

/-- Existing real/imaginary unit-circle coordinates, with their fixed order. -/
abbrev circlePoint : Circle → E2 := KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates

/-- The existing actual knot representative, viewed in its ambient real four-space. -/
def ambientKnot (K : Representative) (z : Circle) : E4 := (K z : E4)

@[simp] theorem circlePoint_norm (z : Circle) : ‖circlePoint z‖ = 1 :=
  KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_norm z

@[simp] theorem ambientKnot_norm (K : Representative) (z : Circle) : ‖ambientKnot K z‖ = 1 := by
  exact mem_sphere_zero_iff_norm.mp (K z).property

/-- Every boundary point of the actual unit two-disk has the existing complex-circle coordinates. -/
theorem exists_circlePoint_of_norm_eq_one (p : E2) (hp : ‖p‖ = 1) :
    ∃ z : Circle, circlePoint z = p := by
  let c : ℂ := Complex.orthonormalBasisOneI.repr.symm p
  have hc : ‖c‖ = 1 :=
    (Complex.orthonormalBasisOneI.repr.symm.norm_map p).trans hp
  let z : Circle := ⟨c, mem_sphere_zero_iff_norm.mpr hc⟩
  refine ⟨z, ?_⟩
  change Complex.orthonormalBasisOneI.repr c = p
  exact Complex.orthonormalBasisOneI.repr.apply_symm_apply p

theorem circlePoint_mem_closedD2 (z : Circle) : circlePoint z ∈ closedD2 := by
  simp [closedD2, Metric.mem_closedBall, dist_zero_right]

theorem interiorD2_subset_closedD2 : interiorD2 ⊆ closedD2 := by
  intro p hp
  simp only [interiorD2, Metric.mem_ball, dist_zero_right] at hp
  simpa only [closedD2, Metric.mem_closedBall, dist_zero_right] using hp.le

/-- The ordered positively oriented coordinate directions of the actual source two-plane. -/
def basis2 (i : Fin 2) : E2 := EuclideanSpace.single i 1

/-- Four actual tangent vectors, in first-sheet then second-sheet orientation order. -/
def doublePointMatrix (f : E2 → E4) (p q : E2) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (![fderiv ℝ f p (basis2 0), fderiv ℝ f p (basis2 1),
    fderiv ℝ f q (basis2 0), fderiv ℝ f q (basis2 1)] : Fin 4 → E4) j i

/-- The actual oriented four-dimensional determinant at two source preimages. -/
def doublePointDeterminant (f : E2 → E4) (p q : E2) : ℝ :=
  Matrix.det (doublePointMatrix f p q)

private def sheetSwap : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 2 * Equiv.swap 1 3

private theorem sheetSwap_sign : Equiv.Perm.sign sheetSwap = 1 := by
  norm_num [sheetSwap, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap']

private theorem doublePointMatrix_swap (f : E2 → E4) (p q : E2) :
    doublePointMatrix f q p = (doublePointMatrix f p q).submatrix id sheetSwap := by
  ext i j
  fin_cases j <;> simp [doublePointMatrix, sheetSwap, Equiv.swap_apply_def]

/-- Swapping the two oriented sheets preserves the actual determinant, since 2×2 swaps are even. -/
theorem doublePointDeterminant_swap (f : E2 → E4) (p q : E2) :
    doublePointDeterminant f p q = doublePointDeterminant f q p := by
  unfold doublePointDeterminant
  rw [doublePointMatrix_swap f p q, Matrix.det_permute', sheetSwap_sign]
  simp

/-- Actual image points having two distinct interior source preimages. -/
def doubleImages (f : E2 → E4) : Set E4 :=
  {x | ∃ p ∈ interiorD2, ∃ q ∈ interiorD2, p ≠ q ∧ f p = x ∧ f q = x}

/-- Actual double images with positive determinant in the fixed ordered ambient basis. -/
def positiveDoubleImages (f : E2 → E4) : Set E4 :=
  {x | ∃ p ∈ interiorD2, ∃ q ∈ interiorD2,
    p ≠ q ∧ f p = x ∧ f q = x ∧ 0 < doublePointDeterminant f p q}

theorem positiveDoubleImages_subset (f : E2 → E4) :
    positiveDoubleImages f ⊆ doubleImages f := by
  rintro x ⟨p, hp, q, hq, hpq, hpx, hqx, _⟩
  exact ⟨p, hp, q, hq, hpq, hpx, hqx⟩

/-- A parametrized collared immersed disk in the actual unit four-ball,
modeled by a smooth ambient Euclidean extension. No nonempty class is assumed. -/
structure ImmersedDisk (K : Representative) where
  map : E2 → E4
  smooth : ContDiff ℝ ∞ map
  regular : ∀ p ∈ closedD2, Function.Injective (fderiv ℝ map p)
  interior_mem : ∀ p ∈ interiorD2, ‖map p‖ < 1
  collarWidth : ℝ
  collarWidth_pos : 0 < collarWidth
  collarWidth_lt_one : collarWidth < 1
  collar_eq : ∀ r : ℝ, r ∈ Icc (1 - collarWidth) 1 → ∀ z : Circle,
    map (r • circlePoint z) = r • ambientKnot K z
  noTriple : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2, ∀ r ∈ interiorD2,
    map p = map q → map p = map r → p = q ∨ p = r ∨ q = r
  transverse : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2,
    p ≠ q → map p = map q → doublePointDeterminant map p q ≠ 0
  finiteDoubleImages : (doubleImages map).Finite

namespace ImmersedDisk
variable {K : Representative}

/-- Literal equality with the actual knot boundary follows from the proved positive collar width. -/
theorem boundary_eq (D : ImmersedDisk K) (z : Circle) : D.map (circlePoint z) = ambientKnot K z := by
  have hr : (1 : ℝ) ∈ Icc (1 - D.collarWidth) 1 := by
    constructor
    · linarith [D.collarWidth_pos]
    · rfl
  simpa only [one_smul] using D.collar_eq 1 hr z

/-- The entire closed disk maps into the actual closed unit four-ball. -/
theorem map_closedD2_norm_le_one (D : ImmersedDisk K) (p : E2) (hp : p ∈ closedD2) :
    ‖D.map p‖ ≤ 1 := by
  have hn : ‖p‖ ≤ 1 := by
    simpa only [closedD2, Metric.mem_closedBall, dist_zero_right] using hp
  rcases lt_or_eq_of_le hn with hlt | heq
  · exact (D.interior_mem p (by
      simpa only [interiorD2, Metric.mem_ball, dist_zero_right] using hlt)).le
  · obtain ⟨z, hz⟩ := exists_circlePoint_of_norm_eq_one p heq
    simp [← hz, D.boundary_eq]
/-- At an actual double image, any other two distinct interior preimages
are the same two sheets in either order, so their determinant has the same sign. -/
theorem determinant_eq_of_double_preimages (D : ImmersedDisk K) (p q r s : E2)
    (hp : p ∈ interiorD2) (hq : q ∈ interiorD2)
    (hr : r ∈ interiorD2) (hs : s ∈ interiorD2)
    (hpq : p ≠ q) (hrs : r ≠ s)
    (heq : D.map p = D.map q) (hpr : D.map p = D.map r) (hps : D.map p = D.map s) :
    doublePointDeterminant D.map p q = doublePointDeterminant D.map r s := by
  have classify : ∀ x ∈ interiorD2, D.map p = D.map x → x = p ∨ x = q := by
    intro x hx hpx
    rcases D.noTriple p hp q hq x hx heq hpx with h | h | h
    · exact (hpq h).elim
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  rcases classify r hr hpr with h₁ | h₁ <;> rcases classify s hs hps with h₂ | h₂
  · exact (hrs (h₁.trans h₂.symm)).elim
  · rw [h₁, h₂]
  · rw [h₁, h₂]
    exact doublePointDeterminant_swap D.map p q
  · exact (hrs (h₁.trans h₂.symm)).elim

/-- Positive actual double images form a finite set, inherited from all actual double images. -/
theorem positiveDoubleImages_finite (D : ImmersedDisk K) : (positiveDoubleImages D.map).Finite :=
  D.finiteDoubleImages.subset (positiveDoubleImages_subset D.map)

end ImmersedDisk

/-- Total number of actual interior double image points, counted once per image. -/
def totalDoublePointCount {K : Representative} (D : ImmersedDisk K) : ℕ :=
  (doubleImages D.map).ncard

/-- Number of actual positive interior double image points in the fixed orientation convention. -/
def positiveDoublePointCount {K : Representative} (D : ImmersedDisk K) : ℕ :=
  (positiveDoubleImages D.map).ncard

theorem positiveDoublePointCount_le_total {K : Representative} (D : ImmersedDisk K) :
    positiveDoublePointCount D ≤ totalDoublePointCount D :=
  Set.ncard_le_ncard (positiveDoubleImages_subset D.map) D.finiteDoubleImages

end KnotHolonomy.Dots.SharedGeometry


