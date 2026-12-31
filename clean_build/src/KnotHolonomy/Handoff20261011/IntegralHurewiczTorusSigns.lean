import KnotHolonomy.Handoff20261011.IntegralTorusGaussCycle

/-!
# Literal sign of exchanging the original two torus clocks

Exchanging the original AddCircle coordinates exchanges the original two
singular triangles exactly. Thus the fixed B-minus-A chain, cycle and class
change sign. This sign statement does not assume an oriented fundamental
class, a rank computation or a degree certificate.
-/
noncomputable section
open CategoryTheory AlgebraicTopology Convexity
open scoped Simplicial Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace KnotHolonomy.Handoff20261011.IntegralHurewiczTorusSigns
open KnotHolonomy.Topology.SingularLoopClass
open IntegralSingularLoopClass IntegralTorusGaussCycle
open TargetLinkingGaussMap (Torus)

/-- Exchange exactly the two original quotient clocks. -/
def torusSwapZ : C(Torus, Torus) := ⟨Prod.swap, continuous_swap⟩

@[simp] theorem torusSwapZ_apply (q : Torus) : torusSwapZ q = (q.2, q.1) := rfl

/-- The actual swap exchanges the first original triangle with the second. -/
theorem mappedTorusSimplexA_swap : mappedTorusSimplexA torusSwapZ = torusSimplexB := rfl

/-- The actual swap exchanges the second original triangle with the first. -/
theorem mappedTorusSimplexB_swap : mappedTorusSimplexB torusSwapZ = torusSimplexA := rfl

/-- Literal B-minus-A changes sign already before the cycle quotient. -/
theorem mappedTorus2ChainZ_swap : mappedTorus2ChainZ torusSwapZ = -torus2ChainZ := by
  rw [mappedTorus2ChainZ_eq_literal, mappedTorusSimplexA_swap, mappedTorusSimplexB_swap,
    torus2ChainZ]
  abel

/-- The actual cycles map retains that literal sign. -/
theorem mappedTorus2CycleZ_swap : mappedTorus2CycleZ torusSwapZ = -torus2CycleZ := by
  apply (cancel_mono ((chainComplexZ Torus).iCycles 2)).1
  rw [mappedTorus2CycleZ_iCycles, mappedTorus2ChainZ_swap, Preadditive.neg_comp,
    torus2CycleZ_iCycles]

theorem mappedTorus2ClassMapZ_swap : mappedTorus2ClassMapZ torusSwapZ = -torus2ClassMapZ := by
  rw [mappedTorus2ClassMapZ, mappedTorus2CycleZ_swap, Preadditive.neg_comp, torus2ClassMapZ]

/-- The fixed original integral torus class changes sign under the original clock swap. -/
theorem mappedTorus2ClassZ_swap : mappedTorus2ClassZ torusSwapZ = -torus2ClassZ := by
  unfold mappedTorus2ClassZ torus2ClassZ
  rw [mappedTorus2ClassMapZ_swap]
  rfl

/-- Exact native homology pushforward of the fixed class. -/
theorem torusSwapZ_homology :
    ((HnFunctorZ 2).map (TopCat.ofHom torusSwapZ)).hom torus2ClassZ = -torus2ClassZ := by
  rw [torus2ClassZ_naturality, mappedTorus2ClassZ_swap]

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Composition is the actual homology functor composition on the same original class. -/
theorem mappedTorus2ClassZ_comp (f : C(Torus, X)) (g : C(X, Y)) :
    ((HnFunctorZ 2).map (TopCat.ofHom g)).hom (mappedTorus2ClassZ f) =
      mappedTorus2ClassZ (g.comp f) := by
  rw [← torus2ClassZ_naturality f, ← torus2ClassZ_naturality (g.comp f)]
  have he : TopCat.ofHom (g.comp f) = TopCat.ofHom f ≫ TopCat.ofHom g := rfl
  rw [he, Functor.map_comp]
  rfl

/-- Every original map sees the negative class when the original clocks are exchanged. -/
theorem mappedTorus2ClassZ_precomp_swap (f : C(Torus, X)) :
    mappedTorus2ClassZ (f.comp torusSwapZ) = -mappedTorus2ClassZ f := by
  rw [← mappedTorus2ClassZ_comp, mappedTorus2ClassZ_swap, map_neg,
    torus2ClassZ_naturality]

end KnotHolonomy.Handoff20261011.IntegralHurewiczTorusSigns
