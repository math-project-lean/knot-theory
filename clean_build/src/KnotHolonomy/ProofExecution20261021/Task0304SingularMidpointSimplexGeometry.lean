import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Explicit midpoint subdivision geometry for the actual topological standard simplices.

This supporting source provides continuous maps only. It does not replace singular
chains by a model and does not claim a compiled result: this file was authored in
SOURCEONLY mode, without running Lean or a native probe.
-/

open CategoryTheory Convexity
open scoped Simplicial

namespace KnotHolonomy.Task0304SingularMidpointSimplexGeometry

universe u

private noncomputable def halfInterval : unitInterval :=
  ⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩

/-- The midpoint of the actual one-simplex, in its second-weight coordinate. -/
noncomputable def midpoint : StdSimplex ℝ (Fin 2) :=
  StdSimplex.homeomorphI.symm halfInterval

private noncomputable def leftInterval : C(unitInterval, unitInterval) where
  toFun t := ⟨(t : ℝ) / 2, by
    constructor
    · linarith [t.property.1]
    · linarith [t.property.2]⟩
  continuous_toFun := by fun_prop

private noncomputable def rightInterval : C(unitInterval, unitInterval) where
  toFun t := ⟨(1 + (t : ℝ)) / 2, by
    constructor
    · linarith [t.property.1]
    · linarith [t.property.2]⟩
  continuous_toFun := by fun_prop

private theorem simplex1_total (s : StdSimplex ℝ (Fin 2)) :
    s.weights 0 + s.weights 1 = 1 := by
  simpa only [Fin.sum_univ_two] using s.total_of_fintype

private theorem simplex2_total (s : StdSimplex ℝ (Fin 3)) :
    s.weights 0 + s.weights 1 + s.weights 2 = 1 := by
  simpa only [Fin.sum_univ_three] using s.total_of_fintype

private noncomputable def triangleInterval : C(StdSimplex ℝ (Fin 3), unitInterval) where
  toFun s := ⟨s.weights 1 / 2 + s.weights 2, by
    constructor
    · linarith [s.weights_nonneg 1, s.weights_nonneg 2]
    · linarith [simplex2_total s, s.weights_nonneg 0, s.weights_nonneg 1]⟩
  continuous_toFun := by fun_prop

/-- The left half of the actual one-simplex: its coordinate is `t / 2`. -/
noncomputable def left : C(StdSimplex ℝ (Fin 2), StdSimplex ℝ (Fin 2)) :=
  (⟨StdSimplex.homeomorphI.symm, StdSimplex.homeomorphI.symm.continuous⟩ :
    C(unitInterval, StdSimplex ℝ (Fin 2))).comp
    (leftInterval.comp
      (⟨StdSimplex.homeomorphI, StdSimplex.homeomorphI.continuous⟩ :
        C(StdSimplex ℝ (Fin 2), unitInterval)))

/-- The right half of the actual one-simplex: its coordinate is `(1 + t) / 2`. -/
noncomputable def right : C(StdSimplex ℝ (Fin 2), StdSimplex ℝ (Fin 2)) :=
  (⟨StdSimplex.homeomorphI.symm, StdSimplex.homeomorphI.symm.continuous⟩ :
    C(unitInterval, StdSimplex ℝ (Fin 2))).comp
    (rightInterval.comp
      (⟨StdSimplex.homeomorphI, StdSimplex.homeomorphI.continuous⟩ :
        C(StdSimplex ℝ (Fin 2), unitInterval)))

/-- The actual two-simplex with ordered image vertices `0, midpoint, 1`. -/
noncomputable def triangle : C(StdSimplex ℝ (Fin 3), StdSimplex ℝ (Fin 2)) :=
  (⟨StdSimplex.homeomorphI.symm, StdSimplex.homeomorphI.symm.continuous⟩ :
    C(unitInterval, StdSimplex ℝ (Fin 2))).comp triangleInterval

@[simp] theorem midpoint_coordinate :
    (StdSimplex.homeomorphI midpoint : ℝ) = 1 / 2 := by
  simp [midpoint, halfInterval]

@[simp] theorem left_coordinate (s : StdSimplex ℝ (Fin 2)) :
    (StdSimplex.homeomorphI (left s) : ℝ) = s.weights 1 / 2 := by
  simp [left, leftInterval, StdSimplex.homeomorphI_apply_coe]

@[simp] theorem right_coordinate (s : StdSimplex ℝ (Fin 2)) :
    (StdSimplex.homeomorphI (right s) : ℝ) = (1 + s.weights 1) / 2 := by
  simp [right, rightInterval, StdSimplex.homeomorphI_apply_coe]

@[simp] theorem triangle_coordinate (s : StdSimplex ℝ (Fin 3)) :
    (StdSimplex.homeomorphI (triangle s) : ℝ) = s.weights 1 / 2 + s.weights 2 := by
  simp [triangle, triangleInterval]

@[simp] theorem left_single_zero : left (.single 0) = .single 0 := by
  apply StdSimplex.homeomorphI.injective
  apply Subtype.ext
  rw [left_coordinate, StdSimplex.homeomorphI_single_zero]
  norm_num

@[simp] theorem left_single_one : left (.single 1) = midpoint := by
  apply StdSimplex.homeomorphI.injective
  apply Subtype.ext
  rw [left_coordinate, midpoint_coordinate]
  norm_num

@[simp] theorem right_single_zero : right (.single 0) = midpoint := by
  apply StdSimplex.homeomorphI.injective
  apply Subtype.ext
  rw [right_coordinate, midpoint_coordinate]
  norm_num

@[simp] theorem right_single_one : right (.single 1) = .single 1 := by
  apply StdSimplex.homeomorphI.injective
  apply Subtype.ext
  rw [right_coordinate, StdSimplex.homeomorphI_single_one]
  norm_num

/-- Coface zero omits vertex zero, so this edge runs from the midpoint to one. -/
theorem triangle_face0 (s : StdSimplex ℝ (Fin 2)) :
    triangle (s.map (SimplexCategory.δ (0 : Fin 3))) = right s := by
  classical
  apply StdSimplex.homeomorphI.injective
  apply Subtype.ext
  rw [triangle_coordinate, right_coordinate]
  simp [StdSimplex.weights_map, Finsupp.mapDomain_fintype,
    Fin.sum_univ_two, SimplexCategory.coe_δ]
  linarith [simplex1_total s]

/-- Coface one omits the midpoint, so this edge is the original one-simplex. -/
theorem triangle_face1 (s : StdSimplex ℝ (Fin 2)) :
    triangle (s.map (SimplexCategory.δ (1 : Fin 3))) = s := by
  classical
  apply StdSimplex.homeomorphI.injective
  apply Subtype.ext
  rw [triangle_coordinate, StdSimplex.homeomorphI_apply_coe]
  simp [StdSimplex.weights_map, Finsupp.mapDomain_fintype,
    Fin.sum_univ_two, SimplexCategory.coe_δ, Fin.succAbove]

/-- Coface two omits vertex two, so this edge runs from zero to the midpoint. -/
theorem triangle_face2 (s : StdSimplex ℝ (Fin 2)) :
    triangle (s.map (SimplexCategory.δ (2 : Fin 3))) = left s := by
  classical
  apply StdSimplex.homeomorphI.injective
  apply Subtype.ext
  rw [triangle_coordinate, left_coordinate]
  simp [StdSimplex.weights_map, Finsupp.mapDomain_fintype,
    Fin.sum_univ_two, SimplexCategory.coe_δ, Fin.succAbove]

private theorem face0_point (s : StdSimplex ℝ (Fin 1)) :
    s.map (SimplexCategory.δ (0 : Fin 2)) = .single 1 := by
  have h : (SimplexCategory.δ (0 : Fin 2) : Fin 1 → Fin 2) = fun _ => 1 := by
    funext i
    fin_cases i
    rfl
  rw [h, StdSimplex.map_const]

private theorem face1_point (s : StdSimplex ℝ (Fin 1)) :
    s.map (SimplexCategory.δ (1 : Fin 2)) = .single 0 := by
  have h : (SimplexCategory.δ (1 : Fin 2) : Fin 1 → Fin 2) = fun _ => 0 := by
    funext i
    fin_cases i
    rfl
  rw [h, StdSimplex.map_const]

/-- The constant midpoint map, lifted to the simplex used by singular simplices. -/
noncomputable def midpointTop :
    (SimplexCategory.toTop.{u}).obj ⦋0⦌ ⟶ (SimplexCategory.toTop.{u}).obj ⦋1⦌ :=
  (TopCat.uliftFunctor.{u}).map
    (TopCat.ofHom (ContinuousMap.const (StdSimplex ℝ (Fin 1)) midpoint))

/-- The left-half map on the actual universe-lifted topological one-simplex. -/
noncomputable def leftTop :
    (SimplexCategory.toTop.{u}).obj ⦋1⦌ ⟶ (SimplexCategory.toTop.{u}).obj ⦋1⦌ :=
  (TopCat.uliftFunctor.{u}).map (TopCat.ofHom left)

/-- The right-half map on the actual universe-lifted topological one-simplex. -/
noncomputable def rightTop :
    (SimplexCategory.toTop.{u}).obj ⦋1⦌ ⟶ (SimplexCategory.toTop.{u}).obj ⦋1⦌ :=
  (TopCat.uliftFunctor.{u}).map (TopCat.ofHom right)

/-- The filling triangle on the actual universe-lifted topological simplices. -/
noncomputable def triangleTop :
    (SimplexCategory.toTop.{u}).obj ⦋2⦌ ⟶ (SimplexCategory.toTop.{u}).obj ⦋1⦌ :=
  (TopCat.uliftFunctor.{u}).map (TopCat.ofHom triangle)

@[simp] theorem face0_leftTop :
    (SimplexCategory.toTop.{u}).map (SimplexCategory.δ (0 : Fin 2)) ≫ leftTop =
      midpointTop := by
  ext s : 1
  change ULift.up (left (s.down.map (SimplexCategory.δ (0 : Fin 2)))) =
    ULift.up midpoint
  rw [face0_point, left_single_one]

@[simp] theorem face1_leftTop :
    (SimplexCategory.toTop.{u}).map (SimplexCategory.δ (1 : Fin 2)) ≫ leftTop =
      (SimplexCategory.toTop.{u}).map (SimplexCategory.δ (1 : Fin 2)) := by
  ext s : 1
  change ULift.up (left (s.down.map (SimplexCategory.δ (1 : Fin 2)))) =
    ULift.up (s.down.map (SimplexCategory.δ (1 : Fin 2)))
  rw [face1_point, left_single_zero]

@[simp] theorem face0_rightTop :
    (SimplexCategory.toTop.{u}).map (SimplexCategory.δ (0 : Fin 2)) ≫ rightTop =
      (SimplexCategory.toTop.{u}).map (SimplexCategory.δ (0 : Fin 2)) := by
  ext s : 1
  change ULift.up (right (s.down.map (SimplexCategory.δ (0 : Fin 2)))) =
    ULift.up (s.down.map (SimplexCategory.δ (0 : Fin 2)))
  rw [face0_point, right_single_one]

@[simp] theorem face1_rightTop :
    (SimplexCategory.toTop.{u}).map (SimplexCategory.δ (1 : Fin 2)) ≫ rightTop =
      midpointTop := by
  ext s : 1
  change ULift.up (right (s.down.map (SimplexCategory.δ (1 : Fin 2)))) =
    ULift.up midpoint
  rw [face1_point, right_single_zero]

@[simp] theorem face0_triangleTop :
    (SimplexCategory.toTop.{u}).map (SimplexCategory.δ (0 : Fin 3)) ≫ triangleTop =
      rightTop := by
  ext s : 1
  change ULift.up (triangle (s.down.map (SimplexCategory.δ (0 : Fin 3)))) =
    ULift.up (right s.down)
  rw [triangle_face0]

@[simp] theorem face1_triangleTop :
    (SimplexCategory.toTop.{u}).map (SimplexCategory.δ (1 : Fin 3)) ≫ triangleTop =
      𝟙 ((SimplexCategory.toTop.{u}).obj ⦋1⦌) := by
  ext s : 1
  change ULift.up (triangle (s.down.map (SimplexCategory.δ (1 : Fin 3)))) = s
  simpa only [triangle_face1] using (ULift.up_down s)

@[simp] theorem face2_triangleTop :
    (SimplexCategory.toTop.{u}).map (SimplexCategory.δ (2 : Fin 3)) ≫ triangleTop =
      leftTop := by
  ext s : 1
  change ULift.up (triangle (s.down.map (SimplexCategory.δ (2 : Fin 3)))) =
    ULift.up (left s.down)
  rw [triangle_face2]

end KnotHolonomy.Task0304SingularMidpointSimplexGeometry


