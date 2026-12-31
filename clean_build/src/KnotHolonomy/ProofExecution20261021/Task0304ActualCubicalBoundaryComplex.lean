import KnotHolonomy.ProofExecution20261021.Task0304ActualCubicalTopBoundary
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Actual Type0 finite cubical boundary complex.  M714's one d3 witness,
all coefficients, and injectivity are retained.  The new d2/d1 are genuine
Finsupp linear maps.  No singular realization or original core completion
is claimed by this auxiliary algebra.  Source draft; native verification
is separate and requires Root registration/admission. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators

namespace M720CubicalBoundaryInternal

private abbrev L := Fin 3 → ℤ
private abbrev V := L →₀ ℚ
private abbrev F := (Fin 3 × L) →₀ ℚ
private def step (i : Fin 3) : L := Pi.single i 1

private def axisProjection (i : Fin 3) : F →ₗ[ℚ] V :=
  Finsupp.lcomapDomain (R := ℚ) (M := ℚ) (fun k : L => (i, k))
    (by intro k l h; exact congrArg Prod.snd h)

private theorem axisProjection_coefficient (i : Fin 3) (f : F) (k : L) :
    axisProjection i f k = f (i, k) := rfl

private def axisInsertion (i : Fin 3) : V →ₗ[ℚ] F :=
  Finsupp.lmapDomain ℚ ℚ (fun k : L => (i, k))

private theorem axisInsertion_coefficient (i j : Fin 3) (c : V) (k : L) :
    axisInsertion i c (j, k) = if i = j then c k else 0 := by
  classical
  change Finsupp.mapDomain (fun l : L => (i, l)) c (j, k) = _
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    exact Finsupp.mapDomain_apply_of_injective
      (fun _ _ h => congrArg Prod.snd h) c k
  · rw [if_neg hij]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨l, hl⟩
    exact hij (congrArg Prod.fst hl)

private def translate (i : Fin 3) : V →ₗ[ℚ] V :=
  Finsupp.lmapDomain ℚ ℚ (fun k : L => k + step i)

private theorem translate_coefficient (i : Fin 3) (c : V) (k : L) :
    translate i c k = c (k - step i) := by
  change Finsupp.mapDomain (fun l : L => l + step i) c k = _
  simpa only [sub_add_cancel] using
    (Finsupp.mapDomain_apply_of_injective
      (f := fun l : L => l + step i)
      (fun _ _ h => add_right_cancel h) c (k - step i))

private def difference (i : Fin 3) : V →ₗ[ℚ] V :=
  translate i - LinearMap.id

private theorem difference_coefficient (i : Fin 3) (c : V) (k : L) :
    difference i c k = c (k - step i) - c k := by
  change translate i c k - c k = _
  rw [translate_coefficient]

private theorem difference_commute (i j : Fin 3) (c : V) :
    difference i (difference j c) = difference j (difference i c) := by
  apply Finsupp.ext
  intro k
  simp only [difference_coefficient]
  rw [show k - step i - step j = k - step j - step i by abel]
  ring

private def row0 : F →ₗ[ℚ] V :=
  -((difference 2).comp (axisProjection 1)) -
    (difference 1).comp (axisProjection 2)
private def row1 : F →ₗ[ℚ] V :=
  -((difference 2).comp (axisProjection 0)) +
    (difference 0).comp (axisProjection 2)
private def row2 : F →ₗ[ℚ] V :=
  (difference 1).comp (axisProjection 0) +
    (difference 0).comp (axisProjection 1)

private def boundary2 : F →ₗ[ℚ] F :=
  (axisInsertion 0).comp row0 + (axisInsertion 1).comp row1 +
    (axisInsertion 2).comp row2

private theorem axisProjection_boundary2_zero (f : F) :
    axisProjection 0 (boundary2 f) = row0 f := by
  apply Finsupp.ext
  intro k
  simp [axisProjection_coefficient, boundary2, axisInsertion_coefficient]

private theorem axisProjection_boundary2_one (f : F) :
    axisProjection 1 (boundary2 f) = row1 f := by
  apply Finsupp.ext
  intro k
  simp [axisProjection_coefficient, boundary2, axisInsertion_coefficient]

private theorem axisProjection_boundary2_two (f : F) :
    axisProjection 2 (boundary2 f) = row2 f := by
  apply Finsupp.ext
  intro k
  simp [axisProjection_coefficient, boundary2, axisInsertion_coefficient]

private theorem boundary2_coefficient_zero (f : F) (k : L) :
    boundary2 f (0, k) = -(f (1, k - Pi.single (2 : Fin 3) 1) - f (1, k)) -
      (f (2, k - Pi.single (1 : Fin 3) 1) - f (2, k)) := by
  change axisProjection 0 (boundary2 f) k = _
  rw [axisProjection_boundary2_zero]
  simp [row0, difference_coefficient, axisProjection_coefficient, step]

private theorem boundary2_coefficient_one (f : F) (k : L) :
    boundary2 f (1, k) = -(f (0, k - Pi.single (2 : Fin 3) 1) - f (0, k)) +
      (f (2, k - Pi.single (0 : Fin 3) 1) - f (2, k)) := by
  change axisProjection 1 (boundary2 f) k = _
  rw [axisProjection_boundary2_one]
  simp [row1, difference_coefficient, axisProjection_coefficient, step]

private theorem boundary2_coefficient_two (f : F) (k : L) :
    boundary2 f (2, k) = (f (0, k - Pi.single (1 : Fin 3) 1) - f (0, k)) +
      (f (1, k - Pi.single (0 : Fin 3) 1) - f (1, k)) := by
  change axisProjection 2 (boundary2 f) k = _
  rw [axisProjection_boundary2_two]
  simp [row2, difference_coefficient, axisProjection_coefficient, step]

private def boundary1 : F →ₗ[ℚ] V :=
  (difference 0).comp (axisProjection 0) +
    (difference 1).comp (axisProjection 1) +
    (difference 2).comp (axisProjection 2)

private theorem boundary1_coefficient (e : F) (k : L) :
    boundary1 e k = ∑ i : Fin 3,
      (e (i, k - Pi.single i 1) - e (i, k)) := by
  simp [boundary1, difference_coefficient, axisProjection_coefficient, step,
    Fin.sum_univ_three] <;> abel

private theorem axisProjection_d3 (d3 : V →ₗ[ℚ] F)
    (h3 : ∀ (c : V) (i : Fin 3) (k : L),
      d3 c (i, k) = (-1 : ℚ) ^ i.val * (c (k - step i) - c k))
    (c : V) (i : Fin 3) :
    axisProjection i (d3 c) = ((-1 : ℚ) ^ i.val) • difference i c := by
  apply Finsupp.ext
  intro k
  change d3 c (i, k) = ((-1 : ℚ) ^ i.val) * (difference i c k)
  rw [h3, difference_coefficient]

private theorem boundary2_comp_d3 (d3 : V →ₗ[ℚ] F)
    (h3 : ∀ (c : V) (i : Fin 3) (k : L),
      d3 c (i, k) = (-1 : ℚ) ^ i.val * (c (k - step i) - c k)) :
    boundary2.comp d3 = 0 := by
  apply LinearMap.ext
  intro c
  change boundary2 (d3 c) = 0
  have hc0 : axisProjection 0 (d3 c) = difference 0 c := by
    simpa using axisProjection_d3 d3 h3 c 0
  have hc1 : axisProjection 1 (d3 c) = -difference 1 c := by
    simpa using axisProjection_d3 d3 h3 c 1
  have hc2 : axisProjection 2 (d3 c) = difference 2 c := by
    simpa using axisProjection_d3 d3 h3 c 2
  have hz0 : axisProjection 0 (boundary2 (d3 c)) = 0 := by
    rw [axisProjection_boundary2_zero]
    simp only [row0, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.comp_apply, hc1, hc2, map_neg, neg_neg]
    rw [difference_commute 2 1 c]
    abel
  have hz1 : axisProjection 1 (boundary2 (d3 c)) = 0 := by
    rw [axisProjection_boundary2_one]
    simp only [row1, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.comp_apply, hc0, hc2]
    rw [difference_commute 2 0 c]
    abel
  have hz2 : axisProjection 2 (boundary2 (d3 c)) = 0 := by
    rw [axisProjection_boundary2_two]
    simp only [row2, LinearMap.add_apply, LinearMap.comp_apply, hc0, hc1, map_neg]
    rw [difference_commute 1 0 c]
    abel
  apply Finsupp.ext
  rintro ⟨i, k⟩
  fin_cases i
  · simpa [axisProjection_coefficient] using
      congrArg (fun v : V => v k) hz0
  · simpa [axisProjection_coefficient] using
      congrArg (fun v : V => v k) hz1
  · simpa [axisProjection_coefficient] using
      congrArg (fun v : V => v k) hz2

private theorem boundary1_comp_boundary2 : boundary1.comp boundary2 = 0 := by
  apply LinearMap.ext
  intro f
  change boundary1 (boundary2 f) = 0
  simp only [boundary1, LinearMap.add_apply, LinearMap.comp_apply]
  rw [axisProjection_boundary2_zero, axisProjection_boundary2_one,
    axisProjection_boundary2_two]
  simp only [row0, row1, row2, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.neg_apply, LinearMap.comp_apply, map_add, map_sub, map_neg]
  rw [difference_commute 0 2 (axisProjection 1 f),
    difference_commute 0 1 (axisProjection 2 f),
    difference_commute 1 2 (axisProjection 0 f)]
  abel

end M720CubicalBoundaryInternal

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualCubicalBoundaryComplex
open M720CubicalBoundaryInternal

/-- The same actual top boundary, extended by finite rational lower cubical
boundaries with all coefficients and both boundary-composition identities. -/
theorem actual_cubical_boundary_complex :
let L := Fin 3 → ℤ
∃ d3 : (L →₀ ℚ) →ₗ[ℚ] ((Fin 3 × L) →₀ ℚ),
  (∀ (c : L →₀ ℚ) (i : Fin 3) (k : L),
    d3 c (i, k) = (-1 : ℚ) ^ i.val *
      (c (k - Pi.single i 1) - c k)) ∧
  Function.Injective d3 ∧
  ∃ d2 : ((Fin 3 × L) →₀ ℚ) →ₗ[ℚ] ((Fin 3 × L) →₀ ℚ),
    (∀ (f : (Fin 3 × L) →₀ ℚ) (k : L),
      d2 f (0, k) = -(f (1, k - Pi.single (2 : Fin 3) 1) - f (1, k))
        - (f (2, k - Pi.single (1 : Fin 3) 1) - f (2, k))) ∧
    (∀ (f : (Fin 3 × L) →₀ ℚ) (k : L),
      d2 f (1, k) = -(f (0, k - Pi.single (2 : Fin 3) 1) - f (0, k))
        + (f (2, k - Pi.single (0 : Fin 3) 1) - f (2, k))) ∧
    (∀ (f : (Fin 3 × L) →₀ ℚ) (k : L),
      d2 f (2, k) = (f (0, k - Pi.single (1 : Fin 3) 1) - f (0, k))
        + (f (1, k - Pi.single (0 : Fin 3) 1) - f (1, k))) ∧
    ∃ d1 : ((Fin 3 × L) →₀ ℚ) →ₗ[ℚ] (L →₀ ℚ),
      (∀ (e : (Fin 3 × L) →₀ ℚ) (k : L),
        d1 e k = ∑ i : Fin 3, (e (i, k - Pi.single i 1) - e (i, k))) ∧
      d2.comp d3 = 0 ∧ d1.comp d2 = 0
 := by
  dsimp only
  have hTop :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualCubicalTopBoundary.actual_cubical_top_boundary
  dsimp only at hTop
  obtain ⟨d3, h3, hinj⟩ := hTop
  refine ⟨d3, h3, hinj, boundary2, boundary2_coefficient_zero,
    boundary2_coefficient_one, boundary2_coefficient_two,
    boundary1, boundary1_coefficient, ?_, boundary1_comp_boundary2⟩
  exact boundary2_comp_d3 d3 h3

end KnotHolonomy.ProofExecution20261021.Task0304ActualCubicalBoundaryComplex
