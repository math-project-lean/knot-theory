import KnotHolonomy.Geometry.SurfaceHomology
import Mathlib.Topology.Homotopy.Path
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Literal based loops as actual rational singular homology classes

The one-simplex uses the actual standard-simplex/unit-interval homeomorphism.
The target is the unchanged singular homology functor of SurfaceHomology.
All boundary identities below use literal singular two-simplices.
-/
noncomputable section
open CategoryTheory Convexity
open scoped Simplicial Topology
set_option backward.isDefEq.respectTransparency false
universe u
namespace KnotHolonomy.Topology.SingularLoopClass
open Geometry.SurfaceHomology

variable {X : Type u} [TopologicalSpace X]

abbrev singularSet (X : Type u) [TopologicalSpace X] := TopCat.toSSet.obj (TopCat.of X)
abbrev chainComplexQ (X : Type u) [TopologicalSpace X] :=
  (singularSet X).chainComplex rationalCoefficient.{u}

/-- The pinned actual topological one-simplex/unit-interval homeomorphism. -/
abbrev oneSimplexHomeomorph : StdSimplex ℝ (Fin 2) ≃ₜ unitInterval := StdSimplex.homeomorphI

/-- Encode an actual continuous topological simplex in the actual singular simplicial set. -/
def singularSimplex {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n + 1)), X)) :
    (singularSet X) _⦋n⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)).symm σ

/-- The actual affine face inclusion. -/
def faceMap {n : ℕ} (i : Fin (n + 2)) :
    C(StdSimplex ℝ (Fin (n + 1)), StdSimplex ℝ (Fin (n + 2))) :=
  ⟨StdSimplex.map (SimplexCategory.δ i), StdSimplex.continuous_map ℝ _⟩

@[simp] theorem singularSimplex_face {n : ℕ}
    (σ : C(StdSimplex ℝ (Fin (n + 2)), X)) (i : Fin (n + 2)) :
    (singularSet X).δ i (singularSimplex σ) = singularSimplex (σ.comp (faceMap i)) := by
  rfl

/-- A literal constant singular simplex. -/
def constantSimplex (n : ℕ) (x : X) : (singularSet X) _⦋n⦌ :=
  singularSimplex (ContinuousMap.const _ x)

@[simp] theorem constantSimplex_face (n : ℕ) (x : X) (i : Fin (n + 2)) :
    (singularSet X).δ i (constantSimplex (n + 1) x) = constantSimplex n x := by
  rfl

/-- The actual singular edge traversing a path in the direction from vertex 0 to vertex 1. -/
def pathSimplex {x y : X} (γ : Path x y) : (singularSet X) _⦋1⦌ :=
  singularSimplex (γ.toContinuousMap.comp (⟨oneSimplexHomeomorph, oneSimplexHomeomorph.continuous⟩ : C(StdSimplex ℝ (Fin 2), unitInterval)))

@[simp] theorem pathSimplex_face_zero {x y : X} (γ : Path x y) :
    (singularSet X).δ 0 (pathSimplex γ) = constantSimplex 0 y := by
  rw [pathSimplex, singularSimplex_face, constantSimplex]
  congr 1
  ext p
  have hp : p = StdSimplex.single 0 := Subsingleton.elim _ _
  subst p
  change γ (oneSimplexHomeomorph (StdSimplex.map _ (StdSimplex.single 0))) = _
  rw [StdSimplex.map_single]
  change γ (oneSimplexHomeomorph (StdSimplex.single 1)) = y
  simp [oneSimplexHomeomorph]

@[simp] theorem pathSimplex_face_one {x y : X} (γ : Path x y) :
    (singularSet X).δ 1 (pathSimplex γ) = constantSimplex 0 x := by
  rw [pathSimplex, singularSimplex_face, constantSimplex]
  congr 1
  ext p
  have hp : p = StdSimplex.single 0 := Subsingleton.elim _ _
  subst p
  change γ (oneSimplexHomeomorph (StdSimplex.map _ (StdSimplex.single 0))) = _
  rw [StdSimplex.map_single]
  change γ (oneSimplexHomeomorph (StdSimplex.single 0)) = x
  simp [oneSimplexHomeomorph]

/-- The actual coefficient summand of the singular edge of a path. -/
def pathChain {x y : X} (γ : Path x y) : rationalCoefficient.{u} ⟶ (chainComplexQ X).X 1 :=
  (singularSet X).ιChainComplex (pathSimplex γ)

theorem pathChain_boundary {x y : X} (γ : Path x y) :
    pathChain γ ≫ (chainComplexQ X).d 1 0 =
      (singularSet X).ιChainComplex (constantSimplex 0 y) -
        (singularSet X).ιChainComplex (constantSimplex 0 x) := by
  rw [pathChain, SSet.ιChainComplex_d]
  simp [Fin.sum_univ_two, sub_eq_add_neg]

theorem loopChain_cycle {x : X} (γ : Path x x) :
    pathChain γ ≫ (chainComplexQ X).d 1 0 = 0 := by
  rw [pathChain_boundary, sub_self]

/-- The actual cycle induced by a literal based loop, using the categorical kernel. -/
def loopCycle {x : X} (γ : Path x x) : rationalCoefficient.{u} ⟶ (chainComplexQ X).cycles 1 :=
  (chainComplexQ X).liftCycles (pathChain γ) 0 (by simp) (loopChain_cycle γ)

@[simp] theorem loopCycle_iCycles {x : X} (γ : Path x x) :
    loopCycle γ ≫ (chainComplexQ X).iCycles 1 = pathChain γ := by
  simp [loopCycle]

/-- The actual homology morphism determined by the loop cycle. -/
def loopClassMap {x : X} (γ : Path x x) : rationalCoefficient.{u} ⟶ H1Object X :=
  loopCycle γ ≫ (chainComplexQ X).homologyπ 1

/-- The actual rational H1 class, evaluated on the rank-one coefficient generator. -/
def loopClass {x : X} (γ : Path x x) : H1Q X :=
  (loopClassMap γ).hom (ULift.up (1 : ℚ))

@[simp] theorem pathSimplex_refl (x : X) : pathSimplex (Path.refl x) = constantSimplex 1 x := by
  rfl

/-- A constant singular edge is literally the boundary of a constant singular triangle. -/
theorem constantSimplex_boundary (x : X) :
    (singularSet X).ιChainComplex (constantSimplex 2 x) ≫ (chainComplexQ X).d 2 1 =
      (singularSet X).ιChainComplex (constantSimplex 1 x) := by
  rw [SSet.ιChainComplex_d]
  simp [Fin.sum_univ_succ]

@[simp] theorem loopClassMap_refl (x : X) : loopClassMap (Path.refl x) = 0 := by
  unfold loopClassMap loopCycle
  apply HomologicalComplex.liftCycles_homologyπ_eq_zero_of_boundary
    (chainComplexQ X) (pathChain (Path.refl x)) 0 (by simp)
    ((singularSet X).ιChainComplex (constantSimplex 2 x))
  exact (constantSimplex_boundary x).symm

@[simp] theorem loopClass_refl (x : X) : loopClass (Path.refl x) = 0 := by
  simp [loopClass]


private theorem triangle_weights_total (p : StdSimplex ℝ (Fin 3)) :
    p.weights 0 + p.weights 1 + p.weights 2 = 1 := by
  simpa only [Fin.sum_univ_three] using p.total_of_fintype

/-- Explicit barycentric coordinates of all three actual face inclusions. -/
theorem faceMap_weights (p : StdSimplex ℝ (Fin 2)) (i j : Fin 3) :
    (faceMap i p).weights j =
      ![![0, p.weights 0, p.weights 1], ![p.weights 0, 0, p.weights 1],
        ![p.weights 0, p.weights 1, 0]] i j := by
  change (p.weights.mapDomain (Fin.succAbove i)) j = _
  rw [Finsupp.mapDomain_fintype]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, Fin.succAbove]

private def triangleWeight (i : Fin 3) : C(StdSimplex ℝ (Fin 3), unitInterval) where
  toFun p := ⟨p.weights i, p.weights_nonneg i, p.weights_apply_le_one i⟩
  continuous_toFun := (StdSimplex.continuous_weights_apply ℝ i).subtype_mk _

private def triangleLastTwo : C(StdSimplex ℝ (Fin 3), unitInterval) where
  toFun p := ⟨p.weights 1 + p.weights 2, add_nonneg (p.weights_nonneg 1) (p.weights_nonneg 2), by
    have hp := triangle_weights_total p
    have h0 := p.weights_nonneg 0
    linarith⟩
  continuous_toFun := ((StdSimplex.continuous_weights_apply ℝ 1).add
    (StdSimplex.continuous_weights_apply ℝ 2)).subtype_mk _

/-- First literal triangle of the unit square: vertices (0,0),(0,1),(1,1). -/
def triangleSquareA : C(StdSimplex ℝ (Fin 3), unitInterval × unitInterval) :=
  triangleWeight 2 |>.prodMk triangleLastTwo

/-- Second literal triangle of the unit square: vertices (0,0),(1,0),(1,1). -/
def triangleSquareB : C(StdSimplex ℝ (Fin 3), unitInterval × unitInterval) :=
  triangleLastTwo.prodMk (triangleWeight 2)

@[simp] theorem triangleSquareA_face_zero (p : StdSimplex ℝ (Fin 2)) :
    triangleSquareA (faceMap 0 p) = (oneSimplexHomeomorph p, 1) := by
  apply Prod.ext <;> apply Subtype.ext
  · simp [triangleSquareA, triangleWeight, faceMap_weights,
      oneSimplexHomeomorph, StdSimplex.homeomorphI_apply_coe]
  · simp [triangleSquareA, triangleLastTwo, faceMap_weights, p.total_fin_two]

@[simp] theorem triangleSquareA_face_one (p : StdSimplex ℝ (Fin 2)) :
    triangleSquareA (faceMap 1 p) = (oneSimplexHomeomorph p, oneSimplexHomeomorph p) := by
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [triangleSquareA, triangleWeight, triangleLastTwo, faceMap_weights,
      oneSimplexHomeomorph, StdSimplex.homeomorphI_apply_coe]

@[simp] theorem triangleSquareA_face_two (p : StdSimplex ℝ (Fin 2)) :
    triangleSquareA (faceMap 2 p) = (0, oneSimplexHomeomorph p) := by
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [triangleSquareA, triangleWeight, triangleLastTwo, faceMap_weights,
      oneSimplexHomeomorph, StdSimplex.homeomorphI_apply_coe]

@[simp] theorem triangleSquareB_face_zero (p : StdSimplex ℝ (Fin 2)) :
    triangleSquareB (faceMap 0 p) = (1, oneSimplexHomeomorph p) := by
  exact congrArg Prod.swap (triangleSquareA_face_zero p)

@[simp] theorem triangleSquareB_face_one (p : StdSimplex ℝ (Fin 2)) :
    triangleSquareB (faceMap 1 p) = (oneSimplexHomeomorph p, oneSimplexHomeomorph p) := by
  exact congrArg Prod.swap (triangleSquareA_face_one p)

@[simp] theorem triangleSquareB_face_two (p : StdSimplex ℝ (Fin 2)) :
    triangleSquareB (faceMap 2 p) = (oneSimplexHomeomorph p, 0) := by
  exact congrArg Prod.swap (triangleSquareA_face_two p)

private def halfTime (t : unitInterval) : unitInterval :=
  ⟨(t : ℝ) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩

private def latterTime (t : unitInterval) : unitInterval :=
  ⟨(1 + (t : ℝ)) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩

private theorem path_trans_half {x y z : X} (γ : Path x y) (δ : Path y z) (t : unitInterval) :
    (γ.trans δ) (halfTime t) = γ t := by
  rw [Path.trans_apply, dite_eq_left (show (halfTime t : ℝ) ≤ 1 / 2 by
    dsimp [halfTime]; linarith [t.property.2])]
  congr 1
  apply Subtype.ext
  dsimp [halfTime]
  ring

private theorem path_trans_latter {x y z : X} (γ : Path x y) (δ : Path y z) (t : unitInterval) :
    (γ.trans δ) (latterTime t) = δ t := by
  rw [Path.trans_apply]
  split_ifs with ht
  · have ht0 : t = 0 := by
      apply Subtype.ext
      change (t : ℝ) = 0
      have htnonneg := t.property.1
      dsimp [latterTime] at ht
      linarith [htnonneg]
    subst t
    rw [δ.source]
    convert γ.target using 1
    congr 1
    apply Subtype.ext
    norm_num [latterTime]
  · congr 1
    apply Subtype.ext
    dsimp [latterTime]
    ring

/-- Affine parameter with vertex times 0, 1/2, 1. -/
def concatenationParameter : C(StdSimplex ℝ (Fin 3), unitInterval) where
  toFun p := ⟨p.weights 1 / 2 + p.weights 2,
    add_nonneg (div_nonneg (p.weights_nonneg 1) (by norm_num)) (p.weights_nonneg 2), by
      have hp := triangle_weights_total p
      have h0 := p.weights_nonneg 0
      have h1 := p.weights_nonneg 1
      linarith⟩
  continuous_toFun := (((StdSimplex.continuous_weights_apply ℝ 1).div_const 2).add
    (StdSimplex.continuous_weights_apply ℝ 2)).subtype_mk _

@[simp] theorem concatenationParameter_face_zero (p : StdSimplex ℝ (Fin 2)) :
    concatenationParameter (faceMap 0 p) = latterTime (oneSimplexHomeomorph p) := by
  apply Subtype.ext
  simp [concatenationParameter, faceMap_weights, latterTime, oneSimplexHomeomorph,
    StdSimplex.homeomorphI_apply_coe]
  have := p.total_fin_two
  linarith

@[simp] theorem concatenationParameter_face_one (p : StdSimplex ℝ (Fin 2)) :
    concatenationParameter (faceMap 1 p) = oneSimplexHomeomorph p := by
  apply Subtype.ext
  simp [concatenationParameter, faceMap_weights,
    oneSimplexHomeomorph, StdSimplex.homeomorphI_apply_coe]

@[simp] theorem concatenationParameter_face_two (p : StdSimplex ℝ (Fin 2)) :
    concatenationParameter (faceMap 2 p) = halfTime (oneSimplexHomeomorph p) := by
  apply Subtype.ext
  simp [concatenationParameter, faceMap_weights, halfTime,
    oneSimplexHomeomorph, StdSimplex.homeomorphI_apply_coe]

/-- Actual singular triangle comparing path concatenation with its two edges. -/
def concatenationSimplex {x y z : X} (γ : Path x y) (δ : Path y z) :
    (singularSet X) _⦋2⦌ :=
  singularSimplex ((γ.trans δ).toContinuousMap.comp concatenationParameter)

@[simp] theorem concatenationSimplex_face_zero {x y z : X} (γ : Path x y) (δ : Path y z) :
    (singularSet X).δ 0 (concatenationSimplex γ δ) = pathSimplex δ := by
  rw [concatenationSimplex, singularSimplex_face, pathSimplex]
  congr 1
  ext p
  exact (congrArg (γ.trans δ) (concatenationParameter_face_zero p)).trans
    (path_trans_latter γ δ _)

@[simp] theorem concatenationSimplex_face_one {x y z : X} (γ : Path x y) (δ : Path y z) :
    (singularSet X).δ 1 (concatenationSimplex γ δ) = pathSimplex (γ.trans δ) := by
  rw [concatenationSimplex, singularSimplex_face, pathSimplex]
  congr 1
  ext p
  exact congrArg (γ.trans δ) (concatenationParameter_face_one p)

@[simp] theorem concatenationSimplex_face_two {x y z : X} (γ : Path x y) (δ : Path y z) :
    (singularSet X).δ 2 (concatenationSimplex γ δ) = pathSimplex γ := by
  rw [concatenationSimplex, singularSimplex_face, pathSimplex]
  congr 1
  ext p
  exact (congrArg (γ.trans δ) (concatenationParameter_face_two p)).trans
    (path_trans_half γ δ _)

theorem concatenationSimplex_boundary {x y z : X} (γ : Path x y) (δ : Path y z) :
    (singularSet X).ιChainComplex (concatenationSimplex γ δ) ≫ (chainComplexQ X).d 2 1 =
      pathChain δ - pathChain (γ.trans δ) + pathChain γ := by
  rw [SSet.ιChainComplex_d]
  simp [Fin.sum_univ_succ, pathChain, sub_eq_add_neg, add_assoc]

/-- Concatenation additivity in actual singular homology, from a literal two-boundary. -/
theorem loopClassMap_trans {x : X} (γ δ : Path x x) :
    loopClassMap (γ.trans δ) = loopClassMap γ + loopClassMap δ := by
  have hb :
      (singularSet X).ιChainComplex (concatenationSimplex γ δ) ≫ (chainComplexQ X).toCycles 2 1 =
        loopCycle δ - loopCycle (γ.trans δ) + loopCycle γ := by
    apply (cancel_mono ((chainComplexQ X).iCycles 1)).1
    simp only [Category.assoc, HomologicalComplex.toCycles_i, Preadditive.add_comp,
      Preadditive.sub_comp, loopCycle_iCycles, concatenationSimplex_boundary]
  have hz : (loopCycle δ - loopCycle (γ.trans δ) + loopCycle γ) ≫
      (chainComplexQ X).homologyπ 1 = 0 := by
    rw [← hb, Category.assoc, HomologicalComplex.toCycles_comp_homologyπ, Limits.comp_zero]
  simp only [Preadditive.add_comp, Preadditive.sub_comp] at hz
  change loopClassMap δ - loopClassMap (γ.trans δ) + loopClassMap γ = 0 at hz
  apply Eq.symm
  apply sub_eq_zero.mp
  calc
    loopClassMap γ + loopClassMap δ - loopClassMap (γ.trans δ) =
      loopClassMap δ - loopClassMap (γ.trans δ) + loopClassMap γ := by abel
    _ = 0 := hz

theorem loopClass_trans {x : X} (γ δ : Path x x) :
    loopClass (γ.trans δ) = loopClass γ + loopClass δ := by
  simp [loopClass, loopClassMap_trans]


/-- The actual shared diagonal path in a based path homotopy. -/
def homotopyDiagonal {x : X} {γ δ : Path x x} (H : Path.Homotopy γ δ) : Path x x where
  toFun t := H (t, t)
  continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_id)
  source' := by simp
  target' := by simp

/-- The first actual singular triangle of the path-homotopy square. -/
def homotopySimplexA {x : X} {γ δ : Path x x} (H : Path.Homotopy γ δ) :
    (singularSet X) _⦋2⦌ :=
  singularSimplex (H.toContinuousMap.comp triangleSquareA)

/-- The second actual singular triangle of the path-homotopy square. -/
def homotopySimplexB {x : X} {γ δ : Path x x} (H : Path.Homotopy γ δ) :
    (singularSet X) _⦋2⦌ :=
  singularSimplex (H.toContinuousMap.comp triangleSquareB)

@[simp] theorem homotopySimplexA_face_zero {x : X} {γ δ : Path x x} (H : Path.Homotopy γ δ) :
    (singularSet X).δ 0 (homotopySimplexA H) = constantSimplex 1 x := by
  rw [homotopySimplexA, singularSimplex_face, constantSimplex]
  congr 1
  ext p
  change H (triangleSquareA (faceMap 0 p)) = x
  rw [triangleSquareA_face_zero]
  exact H.target _

@[simp] theorem homotopySimplexA_face_one {x : X} {γ δ : Path x x} (H : Path.Homotopy γ δ) :
    (singularSet X).δ 1 (homotopySimplexA H) = pathSimplex (homotopyDiagonal H) := by
  rw [homotopySimplexA, singularSimplex_face, pathSimplex]
  congr 1
  ext p
  exact congrArg H (triangleSquareA_face_one p)

@[simp] theorem homotopySimplexA_face_two {x : X} {γ δ : Path x x} (H : Path.Homotopy γ δ) :
    (singularSet X).δ 2 (homotopySimplexA H) = pathSimplex γ := by
  rw [homotopySimplexA, singularSimplex_face, pathSimplex]
  congr 1
  ext p
  change H (triangleSquareA (faceMap 2 p)) = γ (oneSimplexHomeomorph p)
  rw [triangleSquareA_face_two]
  exact H.apply_zero _

@[simp] theorem homotopySimplexB_face_zero {x : X} {γ δ : Path x x} (H : Path.Homotopy γ δ) :
    (singularSet X).δ 0 (homotopySimplexB H) = pathSimplex δ := by
  rw [homotopySimplexB, singularSimplex_face, pathSimplex]
  congr 1
  ext p
  change H (triangleSquareB (faceMap 0 p)) = δ (oneSimplexHomeomorph p)
  rw [triangleSquareB_face_zero]
  exact H.apply_one _

@[simp] theorem homotopySimplexB_face_one {x : X} {γ δ : Path x x} (H : Path.Homotopy γ δ) :
    (singularSet X).δ 1 (homotopySimplexB H) = pathSimplex (homotopyDiagonal H) := by
  rw [homotopySimplexB, singularSimplex_face, pathSimplex]
  congr 1
  ext p
  exact congrArg H (triangleSquareB_face_one p)

@[simp] theorem homotopySimplexB_face_two {x : X} {γ δ : Path x x} (H : Path.Homotopy γ δ) :
    (singularSet X).δ 2 (homotopySimplexB H) = constantSimplex 1 x := by
  rw [homotopySimplexB, singularSimplex_face, constantSimplex]
  congr 1
  ext p
  change H (triangleSquareB (faceMap 2 p)) = x
  rw [triangleSquareB_face_two]
  exact H.source _

/-- The literal signed sum of the two triangles in the homotopy square. -/
def homotopyPrism {x : X} {γ δ : Path x x} (H : Path.Homotopy γ δ) :
    rationalCoefficient.{u} ⟶ (chainComplexQ X).X 2 :=
  (singularSet X).ιChainComplex (homotopySimplexB H) -
    (singularSet X).ιChainComplex (homotopySimplexA H)

/-- The shared diagonal and both fixed endpoint edges cancel as literal singular chains. -/
theorem homotopyPrism_boundary {x : X} {γ δ : Path x x} (H : Path.Homotopy γ δ) :
    homotopyPrism H ≫ (chainComplexQ X).d 2 1 = pathChain δ - pathChain γ := by
  rw [homotopyPrism, Preadditive.sub_comp, SSet.ιChainComplex_d, SSet.ιChainComplex_d]
  simp [Fin.sum_univ_succ, pathChain, sub_eq_add_neg, add_assoc]
  abel

/-- Based path homotopy preserves the actual singular H1 morphism. -/
theorem loopClassMap_homotopy {x : X} {γ δ : Path x x} (H : Path.Homotopy γ δ) :
    loopClassMap γ = loopClassMap δ := by
  have hb : homotopyPrism H ≫ (chainComplexQ X).toCycles 2 1 = loopCycle δ - loopCycle γ := by
    apply (cancel_mono ((chainComplexQ X).iCycles 1)).1
    simp only [Category.assoc, HomologicalComplex.toCycles_i, Preadditive.sub_comp,
      loopCycle_iCycles, homotopyPrism_boundary]
  have hz : (loopCycle δ - loopCycle γ) ≫ (chainComplexQ X).homologyπ 1 = 0 := by
    rw [← hb, Category.assoc, HomologicalComplex.toCycles_comp_homologyπ, Limits.comp_zero]
  simp only [Preadditive.sub_comp] at hz
  change loopClassMap δ - loopClassMap γ = 0 at hz
  exact (sub_eq_zero.mp hz).symm

theorem loopClass_homotopy {x : X} {γ δ : Path x x} (H : Path.Homotopy γ δ) :
    loopClass γ = loopClass δ := by
  simp only [loopClass, loopClassMap_homotopy H]

theorem loopClass_homotopic {x : X} {γ δ : Path x x} (H : Path.Homotopic γ δ) :
    loopClass γ = loopClass δ :=
  loopClass_homotopy H.some

/-- Actual descent to the quotient by based path homotopy. -/
def homotopyLoopClass {x : X} : Path.Homotopic.Quotient x x → H1Q X :=
  Quotient.lift loopClass (fun _ _ h ↦ loopClass_homotopic h)

@[simp] theorem homotopyLoopClass_mk {x : X} (γ : Path x x) :
    homotopyLoopClass (⟦γ⟧ : Path.Homotopic.Quotient x x) = loopClass γ := rfl


/-- Actual based fundamental-group elements map to their actual rational singular H1 classes.
Mathlib's categorical multiplication reverses `Path.trans`; the target is commutative. -/
def fundamentalGroupLoopClass (x : X) : FundamentalGroup X x →* Multiplicative (H1Q X) where
  toFun p := Multiplicative.ofAdd (homotopyLoopClass p.toPath)
  map_one' := by
    change loopClass (Path.refl x) = 0
    exact loopClass_refl x
  map_mul' p q := by
    refine Quotient.inductionOn₂ p q ?_
    intro γ δ
    change loopClass (δ.trans γ) = loopClass γ + loopClass δ
    rw [loopClass_trans, add_comm]

@[simp] theorem fundamentalGroupLoopClass_mk {x : X} (γ : Path x x) :
    fundamentalGroupLoopClass x (FundamentalGroup.fromPath ⟦γ⟧) =
      Multiplicative.ofAdd (loopClass γ) := rfl

/-- The genuine loop-class map factors through the actual commutator quotient. -/
def abelianizedLoopClass (x : X) :
    Abelianization (FundamentalGroup X x) →* Multiplicative (H1Q X) :=
  Abelianization.lift (fundamentalGroupLoopClass x)

@[simp] theorem abelianizedLoopClass_of {x : X} (p : FundamentalGroup X x) :
    abelianizedLoopClass x (Abelianization.of p) = fundamentalGroupLoopClass x p := rfl

end KnotHolonomy.Topology.SingularLoopClass








