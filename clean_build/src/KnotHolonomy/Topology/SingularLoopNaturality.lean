import KnotHolonomy.Topology.SingularLoopClass

/-! Genuine degree-one loop-class naturality, needed for the actual coordinate
circles included from the Skeleton into the actual punctured-torus Domain. -/
noncomputable section
open CategoryTheory
open scoped Simplicial Topology
set_option backward.isDefEq.respectTransparency false
universe u
namespace KnotHolonomy.Topology.SingularLoopNaturality
open Geometry.SurfaceHomology SingularLoopClass
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The actual chain map induced by the actual continuous map. -/
def chainMap (f : C(X, Y)) : chainComplexQ X ⟶ chainComplexQ Y :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) rationalCoefficient

/-- The actual encoded one-simplex is postcomposed with the actual map. -/
theorem pathSimplex_map (f : C(X, Y)) {x y : X} (γ : Path x y) :
    (TopCat.toSSet.map (TopCat.ofHom f)).app _ (pathSimplex γ) =
      pathSimplex (γ.map f.continuous) := rfl

/-- The genuine singular chain summand maps to the genuine mapped-path summand. -/
theorem pathChain_map (f : C(X, Y)) {x y : X} (γ : Path x y) :
    pathChain γ ≫ (chainMap f).f 1 = pathChain (γ.map f.continuous) := by
  rw [pathChain, chainMap, SSet.ι_chainComplexMap_f, pathSimplex_map]
  rfl

/-- Naturality of the actual kernel cycle determined by a literal loop. -/
theorem loopCycle_map (f : C(X, Y)) {x : X} (γ : Path x x) :
    loopCycle γ ≫ HomologicalComplex.cyclesMap (chainMap f) 1 =
      loopCycle (γ.map f.continuous) := by
  apply (cancel_mono ((chainComplexQ Y).iCycles 1)).1
  rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc,
    loopCycle_iCycles, loopCycle_iCycles, pathChain_map]

/-- The actual singular homology morphism carries the actual loop-class morphism. -/
theorem loopClassMap_map (f : C(X, Y)) {x : X} (γ : Path x x) :
    loopClassMap γ ≫ H1Functor.map (TopCat.ofHom f) = loopClassMap (γ.map f.continuous) := by
  change (loopCycle γ ≫ (chainComplexQ X).homologyπ 1) ≫
    HomologicalComplex.homologyMap (chainMap f) 1 =
      loopCycle (γ.map f.continuous) ≫ (chainComplexQ Y).homologyπ 1
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc, loopCycle_map]

/-- The genuine actual H1 element maps to the genuine mapped-loop H1 element. -/
@[simp] theorem loopClass_map (f : C(X, Y)) {x : X} (γ : Path x x) :
    (H1Functor.map (TopCat.ofHom f)).hom (loopClass γ) = loopClass (γ.map f.continuous) := by
  exact congrArg (fun k : rationalCoefficient.{u} ⟶ H1Object Y => k.hom (ULift.up (1 : ℚ)))
    (loopClassMap_map f γ)

end KnotHolonomy.Topology.SingularLoopNaturality