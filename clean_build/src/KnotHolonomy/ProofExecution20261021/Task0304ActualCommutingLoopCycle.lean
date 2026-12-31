import KnotHolonomy.ProofExecution20261021.Task0304ActualCupFillingRankBound
import KnotHolonomy.Topology.SingularLoopClass

noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Simplicial
open KnotHolonomy.Geometry SurfaceHomology
open KnotHolonomy.Topology SingularLoopClass
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularCup11
open KnotHolonomy.ProofExecution20261021.Task0304ActualCupFillingRankBound
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u

-- Both modules are definitionally the same actual singular chain module.
-- This local elaboration bridge uses only its canonical homogeneous Sub.
@[instance_reducible] private def same_actual_chain_sub (X : Type u) [TopologicalSpace X] :
    HSub ((actualChains X).X 2) ((chainComplexQ X).X 2) ((actualChains X).X 2) where
  hSub a b := @Sub.sub ((actualChains X).X 2) inferInstance a
    (show (actualChains X).X 2 from b)

attribute [local instance] same_actual_chain_sub

private theorem same_actual_chain_sub_apply (X : Type u) [TopologicalSpace X]
    (a : (actualChains X).X 2) (b : (chainComplexQ X).X 2) :
    @HSub.hSub ((actualChains X).X 2) ((chainComplexQ X).X 2) ((actualChains X).X 2)
      (same_actual_chain_sub X) a b =
      @Sub.sub ((actualChains X).X 2) inferInstance a
        (show (actualChains X).X 2 from b) := rfl

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualCommutingLoopCycle

private theorem concatenation_unit_boundary
    (X : Type u) [TopologicalSpace X] {x y z : X}
    (alpha : Path x y) (beta : Path y z) :
    ((actualChains X).d 2 1).hom (simplexChain X (concatenationSimplex alpha beta)) =
      simplexChain X (pathSimplex beta) - simplexChain X (pathSimplex (alpha.trans beta)) +
        simplexChain X (pathSimplex alpha) := by
  have h := congrArg
    (fun f : rationalCoefficient.{u} ⟶ (chainComplexQ X).X 1 => f.hom (ULift.up (1 : ℚ)))
    (concatenationSimplex_boundary alpha beta)
  exact h

private theorem prism_unit_boundary
    (X : Type u) [TopologicalSpace X] (x : X) (alpha beta : Path x x)
    (H : Path.Homotopy (alpha.trans beta) (beta.trans alpha)) :
    ((actualChains X).d 2 1).hom ((homotopyPrism H).hom (ULift.up (1 : ℚ))) =
      simplexChain X (pathSimplex (beta.trans alpha)) -
        simplexChain X (pathSimplex (alpha.trans beta)) := by
  have h := congrArg
    (fun f : rationalCoefficient.{u} ⟶ (chainComplexQ X).X 1 => f.hom (ULift.up (1 : ℚ)))
    (homotopyPrism_boundary H)
  exact h

private theorem closed_cochain_constant_edge_zero
    (X : Type u) [TopologicalSpace X] (a : Cochain X 1)
    (ha : a.comp ((actualChains X).d 2 1).hom = 0) (x : X) :
    a (simplexChain X (constantSimplex 1 x)) = 0 := by
  have hboundary := congrArg
    (fun f : rationalCoefficient.{u} ⟶ (chainComplexQ X).X 1 => f.hom (ULift.up (1 : ℚ)))
    (constantSimplex_boundary x)
  change ((actualChains X).d 2 1).hom (simplexChain X (constantSimplex 2 x)) =
    simplexChain X (constantSimplex 1 x) at hboundary
  have hz := LinearMap.congr_fun ha (simplexChain X (constantSimplex 2 x))
  change a (((actualChains X).d 2 1).hom (simplexChain X (constantSimplex 2 x))) = 0 at hz
  rw [hboundary] at hz
  exact hz

/-- Actual commuting based loops give a coefficient-unit four-triangle cycle
with normalized fixed cup value. The original Sigma loops, homotopy and actual
filling are inputs; the same-chain filling rank criterion is consumed directly. -/
theorem actual_commuting_loop_cycle_cup_one_and_filling_rank_bound
    (Sigma W : Type u) [TopologicalSpace Sigma] [TopologicalSpace W]
    [FiniteDimensional ℚ (H1Q Sigma)] (b : C(Sigma,W))
    (hdim : Module.finrank ℚ (H1Q Sigma) ≤ 2)
    (x : Sigma) (alpha beta : Path x x)
    (H : Path.Homotopy (alpha.trans beta) (beta.trans alpha))
    (ellA ellB : H1Q Sigma →ₗ[ℚ] ℚ) (a1 a2 : Cochain Sigma 1)
    (ha1 : a1.comp ((actualChains Sigma).d 2 1).hom = 0)
    (ha2 : a2.comp ((actualChains Sigma).d 2 1).hom = 0)
    (hrepA : a1.comp ((actualChains Sigma).iCycles 1).hom =
      ellA.comp ((actualChains Sigma).homologyπ 1).hom)
    (hrepB : a2.comp ((actualChains Sigma).iCycles 1).hom =
      ellB.comp ((actualChains Sigma).homologyπ 1).hom)
    (hAh : a1 (simplexChain Sigma (pathSimplex alpha)) = 1)
    (hBv : a2 (simplexChain Sigma (pathSimplex beta)) = 1)
    (hAv : a1 (simplexChain Sigma (pathSimplex beta)) = 0) :
    let c := simplexChain Sigma (concatenationSimplex alpha beta) -
      simplexChain Sigma (concatenationSimplex beta alpha) -
      (homotopyPrism H).hom (ULift.up (1 : ℚ))
    let F := ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}).map
      (TopCat.ofHom b)
    let J := (H1Functor.map (TopCat.ofHom b)).hom
    ((actualChains Sigma).d 2 1).hom c = 0 ∧
      actualCup11 Sigma a1 a2 c = 1 ∧
        ∀ d : (actualChains W).X 3,
          (F.f 2).hom c = ((actualChains W).d 3 2).hom d →
          Module.finrank ℚ (LinearMap.range J) ≤ 1 := by
  let c : (actualChains Sigma).X 2 :=
    simplexChain Sigma (concatenationSimplex alpha beta) -
      simplexChain Sigma (concatenationSimplex beta alpha) -
      (homotopyPrism H).hom (ULift.up (1 : ℚ))
  let F := ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}).map
    (TopCat.ofHom b)
  let J := (H1Functor.map (TopCat.ofHom b)).hom
  dsimp only
  have hP := prism_unit_boundary Sigma x alpha beta H
  have hc : ((actualChains Sigma).d 2 1).hom c = 0 := by
    simp only [c, map_sub, concatenation_unit_boundary, hP]
    abel
  have hzA := closed_cochain_constant_edge_zero Sigma a1 ha1 x
  have hzB := closed_cochain_constant_edge_zero Sigma a2 ha2 x
  have hcupAB : actualCup11 Sigma a1 a2
      (simplexChain Sigma (concatenationSimplex alpha beta)) = 1 := by
    simp only [actualCup11_simplex, concatenationSimplex_face_two,
      concatenationSimplex_face_zero, hAh, hBv, one_mul]
  have hcupBA : actualCup11 Sigma a1 a2
      (simplexChain Sigma (concatenationSimplex beta alpha)) = 0 := by
    rw [actualCup11_simplex, concatenationSimplex_face_two,
      concatenationSimplex_face_zero, hAv, zero_mul]
  have hcupPrism : actualCup11 Sigma a1 a2
      ((homotopyPrism H).hom (ULift.up (1 : ℚ))) = 0 := by
    change actualCup11 Sigma a1 a2
      (simplexChain Sigma (homotopySimplexB H) - simplexChain Sigma (homotopySimplexA H)) = 0
    simp only [map_sub, actualCup11_simplex, homotopySimplexB_face_two,
      homotopySimplexA_face_zero, hzA, hzB, zero_mul, mul_zero, sub_zero]
  have hcup : actualCup11 Sigma a1 a2 c = 1 := by
    simp only [c, map_sub, hcupAB, hcupBA, hcupPrism, sub_zero]
  refine ⟨hc, hcup, ?_⟩
  intro d hfill
  exact actual_cup_filling_h1_image_finrank_le_one Sigma W b hdim
    ellA ellB a1 a2 hrepA hrepB c hc (by rw [hcup]; exact one_ne_zero) d hfill

end KnotHolonomy.ProofExecution20261021.Task0304ActualCommutingLoopCycle
