import KnotHolonomy.Family.DoubleTwistLayout

/-!
# Actual separated corner cubes and double-twist regions

All regions are explicit subsets of the actual real three-space. Their
separation follows from the eight concrete vertices and the uniform radius
`1/4`; no region-separation certificate is supplied as an input.
-/

noncomputable section
open Set Function
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Family.DoubleTwistRegions
open DoubleTwistLayout
abbrev Space := SmoothTwistBox.Space

/-- The closed coordinate cube around an actual polygon corner. -/
def cornerCube (m : ℕ) (i : Fin 8) : Set Space :=
  Icc (cornerPoint m i - fun _ => radius) (cornerPoint m i + fun _ => radius)

/-- The first box corridor, including its exact straight collars.
There is no restriction on the third coordinate. -/
def kRegion (m : ℕ) : Set Space :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ width m ∧ -1 ≤ p 1 ∧ p 1 ≤ 1}

/-- The second box corridor, including its exact straight collars.
There is no restriction on the third coordinate. -/
def lRegion (m : ℕ) : Set Space :=
  {p | width m + 4 ≤ p 0 ∧ p 0 ≤ 2 * width m + 4 ∧ -3 ≤ p 1 ∧ p 1 ≤ -1}

/-- Membership means the actual coordinate bounds at every coordinate. -/
theorem mem_cornerCube_iff (m : ℕ) (i : Fin 8) (p : Space) :
    p ∈ cornerCube m i ↔
      ∀ a : Fin 3, cornerPoint m i a - radius ≤ p a ∧
        p a ≤ cornerPoint m i a + radius := by
  simp only [cornerCube, mem_Icc, Pi.le_def, Pi.sub_apply, Pi.add_apply, ← forall_and]

/-- Each actual vertex belongs to its own reserved cube. -/
theorem cornerPoint_mem_cornerCube (m : ℕ) (i : Fin 8) :
    cornerPoint m i ∈ cornerCube m i := by
  rw [mem_cornerCube_iff]
  intro a
  constructor <;> linarith [radius_pos]

/-- Distinct reserved smoothing cubes are actually disjoint. -/
theorem pairwise_cornerCube_disjoint (m : ℕ) :
    Pairwise (fun i j : Fin 8 => Disjoint (cornerCube m i) (cornerCube m j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro p hi hj
  have hi0 := (mem_cornerCube_iff m i p).mp hi 0
  have hi1 := (mem_cornerCube_iff m i p).mp hi 1
  have hj0 := (mem_cornerCube_iff m j p).mp hj 0
  have hj1 := (mem_cornerCube_iff m j p).mp hj 1
  have hA := width_ge_two m
  fin_cases i <;> fin_cases j <;> simp_all [cornerPoint, radius] <;> linarith

/-- Every actual corner cube lies outside the first twist corridor. -/
theorem cornerCube_disjoint_kRegion (m : ℕ) (i : Fin 8) :
    Disjoint (cornerCube m i) (kRegion m) := by
  apply Set.disjoint_left.mpr
  intro p hi hk
  have hi0 := (mem_cornerCube_iff m i p).mp hi 0
  rcases hk with ⟨hk0, hk1, hk2, hk3⟩
  have hA := width_ge_two m
  fin_cases i <;> simp_all [cornerPoint, radius] <;> linarith

/-- Every actual corner cube lies outside the second twist corridor. -/
theorem cornerCube_disjoint_lRegion (m : ℕ) (i : Fin 8) :
    Disjoint (cornerCube m i) (lRegion m) := by
  apply Set.disjoint_left.mpr
  intro p hi hl
  have hi0 := (mem_cornerCube_iff m i p).mp hi 0
  rcases hl with ⟨hl0, hl1, hl2, hl3⟩
  have hA := width_ge_two m
  fin_cases i <;> simp_all [cornerPoint, radius] <;> linarith

/-- The two actual twist corridors are separated by a positive horizontal gap. -/
theorem kRegion_disjoint_lRegion (m : ℕ) : Disjoint (kRegion m) (lRegion m) := by
  apply Set.disjoint_left.mpr
  intro p hk hl
  rcases hk with ⟨hk0, hk1, hk2, hk3⟩
  rcases hl with ⟨hl0, hl1, hl2, hl3⟩
  linarith

/-- All smoothing supports avoid both actual twist corridors. -/
theorem cornerCube_disjoint_twistRegions (m : ℕ) (i : Fin 8) :
    Disjoint (cornerCube m i) (kRegion m ∪ lRegion m) :=
  disjoint_union_right.mpr ⟨cornerCube_disjoint_kRegion m i, cornerCube_disjoint_lRegion m i⟩

end KnotHolonomy.Family.DoubleTwistRegions
