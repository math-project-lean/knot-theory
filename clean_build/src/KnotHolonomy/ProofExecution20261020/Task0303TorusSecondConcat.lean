import KnotHolonomy.ProofExecution20261020.Task0303TorusFirstConcat

/-! Second-variable additivity of the literal integral B-minus-A torus class.
The target swap exchanges the entire two singular triangles; its negative
sign is proved on actual chains and carried through cycles and homology. -/
noncomputable section
open CategoryTheory AlgebraicTopology Convexity
open scoped Simplicial Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261020.Task0303TorusSecondConcat
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralTorusGaussCycle
open Task0303TorusFirstConcat
open TargetLinkingGaussMap (Torus)

private def targetSwap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] :
    C(Y × X, X × Y) :=
  ⟨fun p => (p.2, p.1), continuous_snd.prodMk continuous_fst⟩

private theorem swappedLoopPair_simplexA
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a : X} {b : Y} (alpha : Path a a) (beta : Path b b) :
    mappedTorusSimplexA (targetSwap.comp (loopPairMap beta alpha)) =
      mappedTorusSimplexB (loopPairMap alpha beta) := by
  rfl

private theorem swappedLoopPair_simplexB
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a : X} {b : Y} (alpha : Path a a) (beta : Path b b) :
    mappedTorusSimplexB (targetSwap.comp (loopPairMap beta alpha)) =
      mappedTorusSimplexA (loopPairMap alpha beta) := by
  rfl

private theorem swappedLoopPair_chain
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a : X} {b : Y} (alpha : Path a a) (beta : Path b b) :
    mappedTorus2ChainZ (targetSwap.comp (loopPairMap beta alpha)) =
      -mappedTorus2ChainZ (loopPairMap alpha beta) := by
  rw [mappedTorus2ChainZ_eq_literal, mappedTorus2ChainZ_eq_literal,
    swappedLoopPair_simplexB, swappedLoopPair_simplexA, neg_sub]

private theorem swappedLoopPair_cycle
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a : X} {b : Y} (alpha : Path a a) (beta : Path b b) :
    mappedTorus2CycleZ (targetSwap.comp (loopPairMap beta alpha)) =
      -mappedTorus2CycleZ (loopPairMap alpha beta) := by
  apply (cancel_mono ((chainComplexZ (X × Y)).iCycles 2)).1
  rw [Preadditive.neg_comp, mappedTorus2CycleZ_iCycles,
    mappedTorus2CycleZ_iCycles]
  exact swappedLoopPair_chain alpha beta

private theorem swappedLoopPair_class
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a : X} {b : Y} (alpha : Path a a) (beta : Path b b) :
    mappedTorus2ClassZ (targetSwap.comp (loopPairMap beta alpha)) =
      -mappedTorus2ClassZ (loopPairMap alpha beta) := by
  have h : mappedTorus2ClassMapZ (targetSwap.comp (loopPairMap beta alpha)) =
      -mappedTorus2ClassMapZ (loopPairMap alpha beta) := by
    change (mappedTorus2CycleZ (targetSwap.comp (loopPairMap beta alpha)) ≫
      (chainComplexZ (X × Y)).homologyπ 2) =
        -(mappedTorus2CycleZ (loopPairMap alpha beta) ≫
          (chainComplexZ (X × Y)).homologyπ 2)
    rw [swappedLoopPair_cycle, Preadditive.neg_comp]
  exact congrArg (fun k : integerCoefficient.{0} ⟶ HnObjectZ 2 (X × Y) =>
    k.hom (ULift.up (1 : ℤ))) h

private theorem mappedTorus2ClassZ_postcomp
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(Torus, X)) (g : C(X, Y)) :
    ((HnFunctorZ 2).map (TopCat.ofHom g)).hom (mappedTorus2ClassZ f) =
      mappedTorus2ClassZ (g.comp f) := by
  rw [← torus2ClassZ_naturality f]
  have h := torus2ClassZ_naturality (g.comp f)
  rw [TopCat.ofHom_comp, (HnFunctorZ 2).map_comp, ModuleCat.hom_comp] at h
  exact h

private theorem targetSwap_map_class
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a : X} {b : Y} (alpha : Path a a) (beta : Path b b) :
    ((HnFunctorZ 2).map (TopCat.ofHom (targetSwap (X := X) (Y := Y)))).hom
        (mappedTorus2ClassZ (loopPairMap beta alpha)) =
      -mappedTorus2ClassZ (loopPairMap alpha beta) := by
  rw [mappedTorus2ClassZ_postcomp, swappedLoopPair_class]

/-- Second-variable concatenation in actual integral H2 for every continuous loop.
The swap sign is proved internally from the literal B-minus-A chain. -/
theorem torus2ClassZ_loopPair_second_trans
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a : X} {b : Y} (alpha : Path a a) (beta0 beta1 : Path b b) :
    mappedTorus2ClassZ (loopPairMap alpha (beta0.trans beta1)) =
      mappedTorus2ClassZ (loopPairMap alpha beta0) +
        mappedTorus2ClassZ (loopPairMap alpha beta1) := by
  have h := congrArg
    (((HnFunctorZ 2).map (TopCat.ofHom (targetSwap (X := X) (Y := Y)))).hom)
    (torus2ClassZ_loopPair_first_trans beta0 beta1 alpha)
  rw [map_add, targetSwap_map_class alpha (beta0.trans beta1),
    targetSwap_map_class alpha beta0, targetSwap_map_class alpha beta1] at h
  simpa only [neg_add, neg_neg] using congrArg Neg.neg h

end KnotHolonomy.ProofExecution20261020.Task0303TorusSecondConcat