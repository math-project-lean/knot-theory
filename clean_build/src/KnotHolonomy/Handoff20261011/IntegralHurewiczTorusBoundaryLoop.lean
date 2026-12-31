import KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalBoundary
import KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv

/-!
# The same four-edge native class is the literal square boundary loop

The original interval clocks go right along the lower edge, up the right edge,
left along the upper edge, and down the left edge. The integral opcycle
concatenation and reversal identities identify that actual loop's H1 class
with the connecting boundary of the same B minus A relative class.
-/
noncomputable section
open CategoryTheory AlgebraicTopology Convexity Set
open scoped Simplicial Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Handoff20261011.IntegralHurewiczTorusBoundaryLoop
open IntegralSingularLoopClass IntegralHurewiczEquiv
open IntegralHurewiczTorusLocalCycle IntegralHurewiczTorusLocalBoundary
open KnotHolonomy.Topology.SingularLoopClass
open DifferentialGeometry.Topology

def squareCornerZ (p : SquareZ) (hp : squareInteriorZ p) (right top : Bool) :
    ({p}ᶜ : Set SquareZ) :=
  ⟨(cond right 1 0, cond top 1 0), by
    cases right with
    | false =>
      intro h
      have he : (0 : ℝ) = (p.1 : ℝ) := congrArg (fun q : SquareZ => (q.1 : ℝ)) h
      exact (ne_of_lt hp.1.1) he
    | true =>
      intro h
      have he : (1 : ℝ) = (p.1 : ℝ) := congrArg (fun q : SquareZ => (q.1 : ℝ)) h
      exact (ne_of_lt hp.1.2) he.symm⟩

/-- The original increasing vertical clock, on the selected outer edge. -/
def squareVerticalPathZ (p : SquareZ) (hp : squareInteriorZ p) (right : Bool) :
    Path (squareCornerZ p hp right false) (squareCornerZ p hp right true) where
  toFun t := ⟨(cond right 1 0, t), by
    cases right with
    | false =>
      intro h
      have he : (0 : ℝ) = (p.1 : ℝ) := congrArg (fun q : SquareZ => (q.1 : ℝ)) h
      exact (ne_of_lt hp.1.1) he
    | true =>
      intro h
      have he : (1 : ℝ) = (p.1 : ℝ) := congrArg (fun q : SquareZ => (q.1 : ℝ)) h
      exact (ne_of_lt hp.1.2) he.symm⟩
  continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
  source' := Subtype.ext rfl
  target' := Subtype.ext rfl

/-- The original increasing horizontal clock, on the selected outer edge. -/
def squareHorizontalPathZ (p : SquareZ) (hp : squareInteriorZ p) (top : Bool) :
    Path (squareCornerZ p hp false top) (squareCornerZ p hp true top) where
  toFun t := ⟨(t, cond top 1 0), by
    cases top with
    | false =>
      intro h
      have he : (0 : ℝ) = (p.2 : ℝ) := congrArg (fun q : SquareZ => (q.2 : ℝ)) h
      exact (ne_of_lt hp.2.1) he
    | true =>
      intro h
      have he : (1 : ℝ) = (p.2 : ℝ) := congrArg (fun q : SquareZ => (q.2 : ℝ)) h
      exact (ne_of_lt hp.2.2) he.symm⟩
  continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
  source' := Subtype.ext rfl
  target' := Subtype.ext rfl

theorem squarePuncturedEdgeA0Z_path (p : SquareZ) (hp : squareInteriorZ p) :
    singularSimplex (squarePuncturedEdgeA0Z p hp) =
      pathSimplex (squareHorizontalPathZ p hp true) := by
  rw [pathSimplex]
  apply congrArg singularSimplex
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  change triangleSquareA (faceMap 0 t) = (oneSimplexHomeomorph t, 1)
  exact triangleSquareA_face_zero t

theorem squarePuncturedEdgeA2Z_path (p : SquareZ) (hp : squareInteriorZ p) :
    singularSimplex (squarePuncturedEdgeA2Z p hp) =
      pathSimplex (squareVerticalPathZ p hp false) := by
  rw [pathSimplex]
  apply congrArg singularSimplex
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  change triangleSquareA (faceMap 2 t) = (0, oneSimplexHomeomorph t)
  exact triangleSquareA_face_two t

theorem squarePuncturedEdgeB0Z_path (p : SquareZ) (hp : squareInteriorZ p) :
    singularSimplex (squarePuncturedEdgeB0Z p hp) =
      pathSimplex (squareVerticalPathZ p hp true) := by
  rw [pathSimplex]
  apply congrArg singularSimplex
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  change triangleSquareB (faceMap 0 t) = (1, oneSimplexHomeomorph t)
  exact triangleSquareB_face_zero t

theorem squarePuncturedEdgeB2Z_path (p : SquareZ) (hp : squareInteriorZ p) :
    singularSimplex (squarePuncturedEdgeB2Z p hp) =
      pathSimplex (squareHorizontalPathZ p hp false) := by
  rw [pathSimplex]
  apply congrArg singularSimplex
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  change triangleSquareB (faceMap 2 t) = (oneSimplexHomeomorph t, 0)
  exact triangleSquareB_face_two t

theorem squarePuncturedBoundaryChainZ_eq_paths (p : SquareZ) (hp : squareInteriorZ p) :
    squarePuncturedBoundaryChainZ p hp =
      pathChainZ (squareVerticalPathZ p hp true) +
        pathChainZ (squareHorizontalPathZ p hp false) -
        pathChainZ (squareHorizontalPathZ p hp true) -
        pathChainZ (squareVerticalPathZ p hp false) := by
  rw [squarePuncturedBoundaryChainZ, squarePuncturedEdgeB0Z_path,
    squarePuncturedEdgeB2Z_path, squarePuncturedEdgeA0Z_path, squarePuncturedEdgeA2Z_path]
  rfl

/-- The literal lower/right/upper/left counterclockwise polygon loop. -/
def squareBoundaryLoopZ (p : SquareZ) (hp : squareInteriorZ p) :
    Path (squareCornerZ p hp false false) (squareCornerZ p hp false false) :=
  (squareHorizontalPathZ p hp false).trans
    ((squareVerticalPathZ p hp true).trans
      ((squareHorizontalPathZ p hp true).symm.trans (squareVerticalPathZ p hp false).symm))

/-- Equality in native H1 is proved through the original monic map into opcycles. -/
theorem squarePuncturedBoundaryClassMapZ_eq_loop (p : SquareZ) (hp : squareInteriorZ p) :
    squarePuncturedBoundaryClassMapZ p hp = loopClassMapZ (squareBoundaryLoopZ p hp) := by
  apply (cancel_mono ((chainComplexZ ({p}ᶜ : Set SquareZ)).homologyι 1)).1
  rw [squarePuncturedBoundaryClassMapZ, Category.assoc,
    HomologicalComplex.homology_π_ι, ← Category.assoc,
    squarePuncturedBoundaryCycleZ_iCycles, squarePuncturedBoundaryChainZ_eq_paths,
    loopClassMapZ_homologyι]
  simp only [Preadditive.add_comp, Preadditive.sub_comp]
  change pathOpclassZ (squareVerticalPathZ p hp true) +
      pathOpclassZ (squareHorizontalPathZ p hp false) -
      pathOpclassZ (squareHorizontalPathZ p hp true) -
      pathOpclassZ (squareVerticalPathZ p hp false) = pathOpclassZ (squareBoundaryLoopZ p hp)
  simp only [squareBoundaryLoopZ, pathOpclassZ_trans, pathOpclassZ_symm]
  abel

theorem squarePuncturedBoundaryClassZ_eq_loop (p : SquareZ) (hp : squareInteriorZ p) :
    squarePuncturedBoundaryClassZ p hp = loopClassZ (squareBoundaryLoopZ p hp) := by
  exact congrArg (fun k : integerCoefficient.{0} ⟶ HnObjectZ 1 ({p}ᶜ : Set SquareZ) =>
    k.hom (ULift.up (1 : ℤ))) (squarePuncturedBoundaryClassMapZ_eq_loop p hp)

/-- The actual B minus A connecting boundary is this same original-clock polygon loop. -/
theorem squareRelative2ClassZ_connecting_loop (p : SquareZ) (hp : squareInteriorZ p) :
    integralRelativeConnecting 1 ({p}ᶜ : Set SquareZ) (squareRelative2ClassZ p hp) =
      loopClassZ (squareBoundaryLoopZ p hp) :=
  (squareRelative2ClassZ_connecting p hp).trans (squarePuncturedBoundaryClassZ_eq_loop p hp)

end KnotHolonomy.Handoff20261011.IntegralHurewiczTorusBoundaryLoop
