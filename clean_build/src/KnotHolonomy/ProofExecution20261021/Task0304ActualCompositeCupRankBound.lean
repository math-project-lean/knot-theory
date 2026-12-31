import KnotHolonomy.ProofExecution20261021.Task0304ActualCommutingLoopCycle
import KnotHolonomy.Topology.SingularLoopNaturality
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Simplicial
open KnotHolonomy.Geometry SurfaceHomology
open KnotHolonomy.Topology SingularLoopClass SingularLoopNaturality
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularCup11
open KnotHolonomy.ProofExecution20261021.Task0304ActualH1CocycleRepresentative
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u

open private concatenation_unit_boundary prism_unit_boundary closed_cochain_constant_edge_zero
  from KnotHolonomy.ProofExecution20261021.Task0304ActualCommutingLoopCycle
open private linear_functional_factors_of_kernel_le
  from KnotHolonomy.ProofExecution20261021.Task0304ActualH1CohomologyEvaluation

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualCompositeCupRankBound

/-- Evaluate an actual cocycle representative on the literal coefficient-unit
loop edge, using the actual kernel cycle and actual homology projection. -/
private theorem representative_loop_unit (X : Type u) [TopologicalSpace X]
    (ell : H1Q X →ₗ[ℚ] ℚ) (a : Cochain X 1)
    (hrep : a.comp ((actualChains X).iCycles 1).hom =
      ell.comp ((actualChains X).homologyπ 1).hom)
    {x : X} (gamma : Path x x) :
    a (simplexChain X (pathSimplex gamma)) = ell (loopClass gamma) := by
  let z : (actualChains X).cycles 1 := (loopCycle gamma).hom (ULift.up (1 : ℚ))
  have hh := LinearMap.congr_fun hrep z
  change a (((actualChains X).iCycles 1).hom z) =
    ell (((actualChains X).homologyπ 1).hom z) at hh
  have hi : ((actualChains X).iCycles 1).hom z =
      simplexChain X (pathSimplex gamma) := by
    exact congrArg
      (fun k : rationalCoefficient.{u} ⟶ (chainComplexQ X).X 1 =>
        k.hom (ULift.up (1 : ℚ))) (loopCycle_iCycles gamma)
  have hp : ((actualChains X).homologyπ 1).hom z = loopClass gamma := rfl
  rw [hi, hp] at hh
  exact hh

/-- The existing exact low-degree primitives give this actual four-triangle
cycle and its cup value without assumptions on H1 of X. -/
private theorem normalized_four_triangle_cup_one
    (X : Type u) [TopologicalSpace X] (x : X) (alpha beta : Path x x)
    (H : Path.Homotopy (alpha.trans beta) (beta.trans alpha))
    (a1 a2 : Cochain X 1)
    (ha1 : a1.comp ((actualChains X).d 2 1).hom = 0)
    (ha2 : a2.comp ((actualChains X).d 2 1).hom = 0)
    (hA : a1 (simplexChain X (pathSimplex alpha)) = 1)
    (hB : a2 (simplexChain X (pathSimplex beta)) = 1)
    (hZ : a1 (simplexChain X (pathSimplex beta)) = 0) :
    let c := simplexChain X (concatenationSimplex alpha beta) -
      simplexChain X (concatenationSimplex beta alpha) -
      (show (actualChains X).X 2 from (homotopyPrism H).hom (ULift.up (1 : ℚ)))
    ((actualChains X).d 2 1).hom c = 0 ∧ actualCup11 X a1 a2 c = 1 := by
  let c : (actualChains X).X 2 :=
    simplexChain X (concatenationSimplex alpha beta) -
      simplexChain X (concatenationSimplex beta alpha) -
      (show (actualChains X).X 2 from (homotopyPrism H).hom (ULift.up (1 : ℚ)))
  dsimp only
  have hP := prism_unit_boundary X x alpha beta H
  have hc : ((actualChains X).d 2 1).hom c = 0 := by
    simp only [c, map_sub, concatenation_unit_boundary, hP]
    abel
  have hzA := closed_cochain_constant_edge_zero X a1 ha1 x
  have hzB := closed_cochain_constant_edge_zero X a2 ha2 x
  have hcupAB : actualCup11 X a1 a2
      (simplexChain X (concatenationSimplex alpha beta)) = 1 := by
    simp only [actualCup11_simplex, concatenationSimplex_face_two,
      concatenationSimplex_face_zero, hA, hB, one_mul]
  have hcupBA : actualCup11 X a1 a2
      (simplexChain X (concatenationSimplex beta alpha)) = 0 := by
    rw [actualCup11_simplex, concatenationSimplex_face_two,
      concatenationSimplex_face_zero, hZ, zero_mul]
  have hcupPrism : actualCup11 X a1 a2
      (show (actualChains X).X 2 from (homotopyPrism H).hom (ULift.up (1 : ℚ))) = 0 := by
    change actualCup11 X a1 a2
      (simplexChain X (homotopySimplexB H) - simplexChain X (homotopySimplexA H)) = 0
    simp only [map_sub, actualCup11_simplex, homotopySimplexB_face_two,
      homotopySimplexA_face_zero, hzA, hzB, zero_mul, mul_zero, sub_zero]
  exact ⟨hc, by simp only [map_sub, hcupAB, hcupBA, hcupPrism, sub_zero]⟩

/-- Direct rank control of the original two-dimensional source through SAME
f and SAME b. No finiteness, dimension, injectivity or surjectivity assumption
is imposed on H1 of Sigma. The strong boundary half-bound remains separate. -/
theorem actual_composite_cup_filling_h1_image_finrank_le_one :
    ∀ (T Sigma W : Type u)
    [TopologicalSpace T] [TopologicalSpace Sigma] [TopologicalSpace W]
    [FiniteDimensional ℚ (H1Q T)] (f : C(T, Sigma)) (b : C(Sigma, W))
    (hdimT : Module.finrank ℚ (H1Q T) ≤ 2)
    (x : T) (alpha beta : Path x x)
    (ellA ellB : H1Q T →ₗ[ℚ] ℚ)
    (hAalpha : ellA (loopClass alpha) = 1)
    (hBbeta : ellB (loopClass beta) = 1)
    (hAbeta : ellA (loopClass beta) = 0)
    (H : Path.Homotopy
      ((alpha.map f.continuous).trans (beta.map f.continuous))
      ((beta.map f.continuous).trans (alpha.map f.continuous))),
    let alphaS := alpha.map f.continuous
    let betaS := beta.map f.continuous
    let c := simplexChain Sigma (concatenationSimplex alphaS betaS) -
      simplexChain Sigma (concatenationSimplex betaS alphaS) -
      (show (actualChains Sigma).X 2 from
        (homotopyPrism H).hom (ULift.up (1 : ℚ)))
    let F := ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}).map
      (TopCat.ofHom b)
    let I := (H1Functor.map (TopCat.ofHom f)).hom
    let J := (H1Functor.map (TopCat.ofHom b)).hom
    ∀ d : (actualChains W).X 3,
      (F.f 2).hom c = ((actualChains W).d 3 2).hom d →
      Module.finrank ℚ (LinearMap.range (J.comp I)) ≤ 1 := by
  intro T Sigma W _ _ _ _ f b hdimT x alpha beta ellA ellB hAalpha hBbeta hAbeta H
  let alphaS := alpha.map f.continuous
  let betaS := beta.map f.continuous
  let c : (actualChains Sigma).X 2 :=
    simplexChain Sigma (concatenationSimplex alphaS betaS) -
      simplexChain Sigma (concatenationSimplex betaS alphaS) -
      (show (actualChains Sigma).X 2 from (homotopyPrism H).hom (ULift.up (1 : ℚ)))
  let F := ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}).map
    (TopCat.ofHom b)
  let I := (H1Functor.map (TopCat.ofHom f)).hom
  let J := (H1Functor.map (TopCat.ofHom b)).hom
  let L := J.comp I
  dsimp only
  intro d hfill
  change (F.f 2).hom c = ((actualChains W).d 3 2).hom d at hfill
  change Module.finrank ℚ (LinearMap.range L) ≤ 1
  by_contra hbad
  have htwo : 2 ≤ Module.finrank ℚ (LinearMap.range L) :=
    Nat.succ_le_of_lt (lt_of_not_ge hbad)
  have hdimL : Module.finrank ℚ (H1Q T) ≤ Module.finrank ℚ (LinearMap.range L) :=
    hdimT.trans htwo
  have hdisjoint : Disjoint (⊤ : Submodule ℚ (H1Q T)) (LinearMap.ker L) :=
    Submodule.disjoint_ker_of_finrank_le L (by
      have htop : (⊤ : Submodule ℚ (H1Q T)).map L = LinearMap.range L := Submodule.map_top L
      rw [htop, _root_.finrank_top]
      exact hdimL)
  have hker : LinearMap.ker L = ⊥ := by simpa using hdisjoint
  obtain ⟨LA, hLA⟩ := linear_functional_factors_of_kernel_le L ellA (by rw [hker]; exact bot_le)
  obtain ⟨LB, hLB⟩ := linear_functional_factors_of_kernel_le L ellB (by rw [hker]; exact bot_le)
  obtain ⟨p, hp, hprep⟩ := actual_h1_functional_cocycle_representative W LA
  obtain ⟨q, hq, hqrep⟩ := actual_h1_functional_cocycle_representative W LB
  have hPullA := actual_h1_cocycle_representative_pullback Sigma W b LA p hp hprep
  have hPullB := actual_h1_cocycle_representative_pullback Sigma W b LB q hq hqrep
  let pS : Cochain Sigma 1 := p.comp (F.f 1).hom
  let qS : Cochain Sigma 1 := q.comp (F.f 1).hom
  have hpS : pS.comp ((actualChains Sigma).d 2 1).hom = 0 := hPullA.1
  have hqS : qS.comp ((actualChains Sigma).d 2 1).hom = 0 := hPullB.1
  have hpSrep : pS.comp ((actualChains Sigma).iCycles 1).hom =
      (LA.comp J).comp ((actualChains Sigma).homologyπ 1).hom := hPullA.2
  have hqSrep : qS.comp ((actualChains Sigma).iCycles 1).hom =
      (LB.comp J).comp ((actualChains Sigma).homologyπ 1).hom := hPullB.2
  have hA : pS (simplexChain Sigma (pathSimplex alphaS)) = 1 := by
    have hv := representative_loop_unit Sigma (LA.comp J) pS hpSrep alphaS
    rw [← loopClass_map f alpha] at hv
    change pS (simplexChain Sigma (pathSimplex alphaS)) = LA (L (loopClass alpha)) at hv
    exact hv.trans ((LinearMap.congr_fun hLA (loopClass alpha)).trans hAalpha)
  have hB : qS (simplexChain Sigma (pathSimplex betaS)) = 1 := by
    have hv := representative_loop_unit Sigma (LB.comp J) qS hqSrep betaS
    rw [← loopClass_map f beta] at hv
    change qS (simplexChain Sigma (pathSimplex betaS)) = LB (L (loopClass beta)) at hv
    exact hv.trans ((LinearMap.congr_fun hLB (loopClass beta)).trans hBbeta)
  have hZ : pS (simplexChain Sigma (pathSimplex betaS)) = 0 := by
    have hv := representative_loop_unit Sigma (LA.comp J) pS hpSrep betaS
    rw [← loopClass_map f beta] at hv
    change pS (simplexChain Sigma (pathSimplex betaS)) = LA (L (loopClass beta)) at hv
    exact hv.trans ((LinearMap.congr_fun hLA (loopClass beta)).trans hAbeta)
  have hpair := normalized_four_triangle_cup_one Sigma (f x) alphaS betaS H pS qS hpS hqS hA hB hZ
  have hcup : actualCup11 Sigma pS qS c = 1 := hpair.2
  have hnat := LinearMap.congr_fun (actualCup11_naturality Sigma W b p q) c
  change actualCup11 W p q ((F.f 2).hom c) = actualCup11 Sigma pS qS c at hnat
  have hstokes := LinearMap.congr_fun (actualCup11_cocycle W p q hp hq) d
  change actualCup11 W p q (((actualChains W).d 3 2).hom d) = 0 at hstokes
  rw [hfill] at hnat
  exact one_ne_zero (hcup.symm.trans (hnat.symm.trans hstokes))

end KnotHolonomy.ProofExecution20261021.Task0304ActualCompositeCupRankBound
