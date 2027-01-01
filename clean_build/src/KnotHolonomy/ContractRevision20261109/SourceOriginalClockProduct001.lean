import KnotHolonomy.ContractRevision20261109.SourceOriginalCircleTorus001
import KnotHolonomy.ContractRevision20261109.SourceSquarePositiveClockBoundary001

/-! The shuffle of the actual original positive loops is the same B-minus-A
chain of the two original quotient clocks. The coefficient change retains
these literal simplices and their ordered signs. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology Convexity
open scoped Topology Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261109.SourceOriginalClockProduct001
open DifferentialGeometry.Topology KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Topology.SingularLoopNaturality
open KnotHolonomy.Handoff20261011.IntegralTorusGaussCycle
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap (Torus)
open SourceOriginalCircleTorus001 SourceOriginalRationalTorus001 SourceLoopCircle001
open SourceSingularProductPrism001 SourceIntegralSingularProduct001 SourceIntegralPathBoundaries001
open SourceIntegralChainQInterface001 SourceRationalChainElement001 SourceIntegerRationalChain001

theorem oneSimplex_lastTwo_B (t:StdSimplex ℝ (Fin 3)) :
    oneSimplexHomeomorph (StdSimplex.map (![0,1,1]:Fin 3→Fin 2) t)=(triangleSquareB t).1 := by
  apply Subtype.ext
  change (t.weights.mapDomain (![0,1,1]:Fin 3→Fin 2)) 1=t.weights 1+t.weights 2
  rw [Finsupp.mapDomain_fintype]
  norm_num [Fin.sum_univ_three]

theorem oneSimplex_last_B (t:StdSimplex ℝ (Fin 3)) :
    oneSimplexHomeomorph (StdSimplex.map (![0,0,1]:Fin 3→Fin 2) t)=(triangleSquareB t).2 := by
  apply Subtype.ext
  change (t.weights.mapDomain (![0,0,1]:Fin 3→Fin 2)) 1=t.weights 2
  rw [Finsupp.mapDomain_fintype]
  norm_num [Fin.sum_univ_three]

theorem oneSimplex_lastTwo_A (t:StdSimplex ℝ (Fin 3)) :
    oneSimplexHomeomorph (StdSimplex.map (![0,1,1]:Fin 3→Fin 2) t)=(triangleSquareA t).2 :=
  oneSimplex_lastTwo_B t

theorem oneSimplex_last_A (t:StdSimplex ℝ (Fin 3)) :
    oneSimplexHomeomorph (StdSimplex.map (![0,0,1]:Fin 3→Fin 2) t)=(triangleSquareA t).1 :=
  oneSimplex_last_B t

theorem originalClockSimplexB :
    integralSingularSimplexMap 2 originalTorusCircleMap torusSimplexB=
      productSimplex (pathSimplex positiveLoop) (pathSimplex positiveLoop) ![0,1,1] ![0,0,1] := by
  apply (integralSingularSimplexEquiv 2 (Circle×Circle)).injective
  apply ContinuousMap.ext
  intro t
  change (originalClockCircle (((triangleSquareB t).1:ℝ):_),
    originalClockCircle (((triangleSquareB t).2:ℝ):_))=
      (positiveLoop (oneSimplexHomeomorph (StdSimplex.map (![0,1,1]:Fin 3→Fin 2) t)),
       positiveLoop (oneSimplexHomeomorph (StdSimplex.map (![0,0,1]:Fin 3→Fin 2) t)))
  rw [oneSimplex_lastTwo_B,oneSimplex_last_B,originalClockCircle_param,originalClockCircle_param]
  rfl

theorem originalClockSimplexA :
    integralSingularSimplexMap 2 originalTorusCircleMap torusSimplexA=
      productSimplex (pathSimplex positiveLoop) (pathSimplex positiveLoop) ![0,0,1] ![0,1,1] := by
  apply (integralSingularSimplexEquiv 2 (Circle×Circle)).injective
  apply ContinuousMap.ext
  intro t
  change (originalClockCircle (((triangleSquareA t).1:ℝ):_),
    originalClockCircle (((triangleSquareA t).2:ℝ):_))=
      (positiveLoop (oneSimplexHomeomorph (StdSimplex.map (![0,0,1]:Fin 3→Fin 2) t)),
       positiveLoop (oneSimplexHomeomorph (StdSimplex.map (![0,1,1]:Fin 3→Fin 2) t)))
  rw [oneSimplex_last_A,oneSimplex_lastTwo_A,originalClockCircle_param,originalClockCircle_param]
  rfl

theorem originalCircleTorus_product_chain :
    chainProduct11 (pathChainI positiveLoop) (pathChainI positiveLoop)=
      (integralSingularChainMap originalTorusCircleMap).f 2
        (integralSimplexChain 2 torusSimplexB-integralSimplexChain 2 torusSimplexA) := by
  simp only [pathChainI,chainProduct11,extendProduct_simplex,product11,map_sub,
    integralSimplexChain_map,originalClockSimplexB,originalClockSimplexA]

universe u
theorem rationalElement_map_one {M:ModuleCat.{u} ℚ} (f:rationalCoefficient.{u}⟶M) :
    rationalElement (f (ULift.up (1:ℚ)))=f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change z.down • f.hom (ULift.up (1:ℚ))=f.hom z
  rw [←map_smul]
  congr 1
  apply ULift.ext
  simp

theorem integralElementQ_simplex {X:Type u} [TopologicalSpace X] (n:ℕ)
    (σ:integralSingularSimplex n X) :
    integralElementQ n (integralSimplexChain n σ)=(singularSet X).ιChainComplex σ := by
  change rationalElement ((integerRationalChainMap (singularSet X)).f n
    (((singularSet X).ιChainComplex
      (R:=KnotHolonomy.Handoff20261011.IntegralSingularLoopClass.integerCoefficient) σ)
      (ULift.up (1:ℤ))))=_
  rw [integerRationalChainMap_simplex_one,rationalElement_map_one]

theorem integralElementQ_sub {X:Type u} [TopologicalSpace X] (n:ℕ)
    (a b:(integralSingularChains X).X n) :
    integralElementQ n (a-b)=integralElementQ n a-integralElementQ n b := by
  simp only [sub_eq_add_neg,integralElementQ_add,integralElementQ_neg]

theorem originalCircleTorus_product_rational_chain :
    integralElementQ 2 (chainProduct11 (pathChainI positiveLoop) (pathChainI positiveLoop))=
      originalTorus2ChainQ ≫ (chainMap originalTorusCircleMap).f 2 := by
  rw [originalCircleTorus_product_chain,←integralElementQ_naturality,
    integralElementQ_sub,integralElementQ_simplex,integralElementQ_simplex]
  rfl

#print axioms originalCircleTorus_product_rational_chain
end KnotHolonomy.ContractRevision20261109.SourceOriginalClockProduct001
