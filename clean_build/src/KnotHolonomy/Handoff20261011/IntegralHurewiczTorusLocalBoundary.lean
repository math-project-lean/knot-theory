import KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle

/-!
# The actual connecting boundary of the fixed square relative class

The original right and lower edges occur with coefficient +1, while the
original upper and left edges occur with coefficient -1. They avoid the same
interior point. The pinned connecting-map formula on actual representatives
identifies their native H1 class with the boundary of the relative B minus A
class, without supplying an orientation or degree hypothesis.
-/
noncomputable section
open CategoryTheory AlgebraicTopology Convexity Set
open scoped Simplicial Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalBoundary
open IntegralSingularLoopClass IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Topology.SingularLoopClass
open DifferentialGeometry.Topology

/-- Lift the original simplex to the actual subspace it already meets. -/
def liftSimplexToPairZ {X : Type} [TopologicalSpace X] (n : ℕ) (A : Set X)
    (σ : C(StdSimplex ℝ (Fin (n + 1)), X)) (hσ : ∀ t, σ t ∈ A) :
    C(StdSimplex ℝ (Fin (n + 1)), A) :=
  ⟨fun t => ⟨σ t, hσ t⟩, σ.continuous.subtype_mk _⟩

theorem liftSimplexToPairZ_inclusionChain {X : Type} [TopologicalSpace X]
    (n : ℕ) (A : Set X) (σ : C(StdSimplex ℝ (Fin (n + 1)), X))
    (hσ : ∀ t, σ t ∈ A) :
    (singularSet A).ιChainComplex (singularSimplex (liftSimplexToPairZ n A σ hσ)) ≫
      (chainMapZ (singularSubspaceInclusion A)).f n =
    (singularSet X).ιChainComplex (R := integerCoefficient.{0}) (singularSimplex σ) := by
  rw [chainMapZ, SSet.ι_chainComplexMap_f]
  rfl

def squarePuncturedEdgeA0Z (p : SquareZ) (hp : squareInteriorZ p) :
    C(StdSimplex ℝ (Fin 2), ({p}ᶜ : Set SquareZ)) :=
  liftSimplexToPairZ 1 _ (triangleSquareA.comp (faceMap (0 : Fin 3))) (by
    intro t
    change triangleSquareA (faceMap 0 t) ≠ p
    rw [triangleSquareA_face_zero]
    intro h
    have he : (1 : ℝ) = (p.2 : ℝ) := congrArg (fun q : SquareZ => (q.2 : ℝ)) h
    exact (ne_of_lt hp.2.2) he.symm)

def squarePuncturedEdgeA2Z (p : SquareZ) (hp : squareInteriorZ p) :
    C(StdSimplex ℝ (Fin 2), ({p}ᶜ : Set SquareZ)) :=
  liftSimplexToPairZ 1 _ (triangleSquareA.comp (faceMap (2 : Fin 3))) (by
    intro t
    change triangleSquareA (faceMap 2 t) ≠ p
    rw [triangleSquareA_face_two]
    intro h
    have he : (0 : ℝ) = (p.1 : ℝ) := congrArg (fun q : SquareZ => (q.1 : ℝ)) h
    exact (ne_of_lt hp.1.1) he)

def squarePuncturedEdgeB0Z (p : SquareZ) (hp : squareInteriorZ p) :
    C(StdSimplex ℝ (Fin 2), ({p}ᶜ : Set SquareZ)) :=
  liftSimplexToPairZ 1 _ (triangleSquareB.comp (faceMap (0 : Fin 3))) (by
    intro t
    change triangleSquareB (faceMap 0 t) ≠ p
    rw [triangleSquareB_face_zero]
    intro h
    have he : (1 : ℝ) = (p.1 : ℝ) := congrArg (fun q : SquareZ => (q.1 : ℝ)) h
    exact (ne_of_lt hp.1.2) he.symm)

def squarePuncturedEdgeB2Z (p : SquareZ) (hp : squareInteriorZ p) :
    C(StdSimplex ℝ (Fin 2), ({p}ᶜ : Set SquareZ)) :=
  liftSimplexToPairZ 1 _ (triangleSquareB.comp (faceMap (2 : Fin 3))) (by
    intro t
    change triangleSquareB (faceMap 2 t) ≠ p
    rw [triangleSquareB_face_two]
    intro h
    have he : (0 : ℝ) = (p.2 : ℝ) := congrArg (fun q : SquareZ => (q.2 : ℝ)) h
    exact (ne_of_lt hp.2.1) he)

/-- The original four outer edges with their actual alternating boundary signs. -/
def squarePuncturedBoundaryChainZ (p : SquareZ) (hp : squareInteriorZ p) :
    integerCoefficient.{0} ⟶ (chainComplexZ ({p}ᶜ : Set SquareZ)).X 1 :=
  (singularSet ({p}ᶜ : Set SquareZ)).ιChainComplex (singularSimplex (squarePuncturedEdgeB0Z p hp)) +
    (singularSet ({p}ᶜ : Set SquareZ)).ιChainComplex (singularSimplex (squarePuncturedEdgeB2Z p hp)) -
    (singularSet ({p}ᶜ : Set SquareZ)).ιChainComplex (singularSimplex (squarePuncturedEdgeA0Z p hp)) -
    (singularSet ({p}ᶜ : Set SquareZ)).ιChainComplex (singularSimplex (squarePuncturedEdgeA2Z p hp))

/-- The inclusion is literally the differential of the same fixed square two-chain. -/
theorem squarePuncturedBoundaryChainZ_inclusion (p : SquareZ) (hp : squareInteriorZ p) :
    squarePuncturedBoundaryChainZ p hp ≫
      (chainMapZ (singularSubspaceInclusion ({p}ᶜ : Set SquareZ))).f 1 =
    square2ChainZ ≫ (chainComplexZ SquareZ).d 2 1 := by
  simp only [squarePuncturedBoundaryChainZ, Preadditive.sub_comp, Preadditive.add_comp,
    squarePuncturedEdgeB0Z, squarePuncturedEdgeB2Z, squarePuncturedEdgeA0Z,
    squarePuncturedEdgeA2Z, liftSimplexToPairZ_inclusionChain]
  change
    (singularSet SquareZ).ιChainComplex ((singularSet SquareZ).δ (0 : Fin 3) squareSimplexBZ) +
      (singularSet SquareZ).ιChainComplex ((singularSet SquareZ).δ (2 : Fin 3) squareSimplexBZ) -
      (singularSet SquareZ).ιChainComplex ((singularSet SquareZ).δ (0 : Fin 3) squareSimplexAZ) -
      (singularSet SquareZ).ιChainComplex ((singularSet SquareZ).δ (2 : Fin 3) squareSimplexAZ) = _
  rw [square2ChainZ_boundary_literal, squareSimplexB_face_oneZ]
  abel

/-- The original subspace inclusion is monic, so this literal boundary is a cycle. -/
theorem squarePuncturedBoundaryChainZ_cycle (p : SquareZ) (hp : squareInteriorZ p) :
    squarePuncturedBoundaryChainZ p hp ≫
      (chainComplexZ ({p}ᶜ : Set SquareZ)).d 1 0 = 0 := by
  letI : Mono (chainMapZ (singularSubspaceInclusion ({p}ᶜ : Set SquareZ))) :=
    integralSingularChainMap_subspace_mono _
  apply (cancel_mono ((chainMapZ (singularSubspaceInclusion ({p}ᶜ : Set SquareZ))).f 0)).1
  rw [Limits.zero_comp, Category.assoc, ← HomologicalComplex.Hom.comm,
    ← Category.assoc, squarePuncturedBoundaryChainZ_inclusion, Category.assoc,
    HomologicalComplex.d_comp_d, Limits.comp_zero]

def squarePuncturedBoundaryCycleZ (p : SquareZ) (hp : squareInteriorZ p) :
    integerCoefficient.{0} ⟶ (chainComplexZ ({p}ᶜ : Set SquareZ)).cycles 1 :=
  (chainComplexZ ({p}ᶜ : Set SquareZ)).liftCycles (squarePuncturedBoundaryChainZ p hp)
    0 (by simp) (squarePuncturedBoundaryChainZ_cycle p hp)

@[simp] theorem squarePuncturedBoundaryCycleZ_iCycles (p : SquareZ) (hp : squareInteriorZ p) :
    squarePuncturedBoundaryCycleZ p hp ≫ (chainComplexZ ({p}ᶜ : Set SquareZ)).iCycles 1 =
      squarePuncturedBoundaryChainZ p hp := by
  simp [squarePuncturedBoundaryCycleZ]

def squarePuncturedBoundaryClassMapZ (p : SquareZ) (hp : squareInteriorZ p) :
    integerCoefficient.{0} ⟶ HnObjectZ 1 ({p}ᶜ : Set SquareZ) :=
  squarePuncturedBoundaryCycleZ p hp ≫ (chainComplexZ ({p}ᶜ : Set SquareZ)).homologyπ 1

def squarePuncturedBoundaryClassZ (p : SquareZ) (hp : squareInteriorZ p) :
    HnZ 1 ({p}ᶜ : Set SquareZ) :=
  (squarePuncturedBoundaryClassMapZ p hp).hom (ULift.up (1 : ℤ))

/-- The original snake-map connecting morphism evaluates on the original representatives. -/
theorem squareRelative2ClassMapZ_connecting (p : SquareZ) (hp : squareInteriorZ p) :
    squareRelative2ClassMapZ p hp ≫
      (integralRelativeChainSequence_shortExact ({p}ᶜ : Set SquareZ)).δ 2 1 (by simp) =
    squarePuncturedBoundaryClassMapZ p hp := by
  exact (integralRelativeChainSequence_shortExact ({p}ᶜ : Set SquareZ)).δ_eq 2 1 (by simp)
    (squareRelative2ChainZ p) (squareRelative2ChainZ_boundary p hp) square2ChainZ rfl
    (squarePuncturedBoundaryChainZ p hp) (squarePuncturedBoundaryChainZ_inclusion p hp) 0 (by simp)

/-- Actual relative H2 goes to the actual four-edge H1 class, retaining every sign. -/
theorem squareRelative2ClassZ_connecting (p : SquareZ) (hp : squareInteriorZ p) :
    integralRelativeConnecting 1 ({p}ᶜ : Set SquareZ) (squareRelative2ClassZ p hp) =
      squarePuncturedBoundaryClassZ p hp := by
  exact congrArg (fun k : integerCoefficient.{0} ⟶ HnObjectZ 1 ({p}ᶜ : Set SquareZ) =>
    k.hom (ULift.up (1 : ℤ))) (squareRelative2ClassMapZ_connecting p hp)

end KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalBoundary
