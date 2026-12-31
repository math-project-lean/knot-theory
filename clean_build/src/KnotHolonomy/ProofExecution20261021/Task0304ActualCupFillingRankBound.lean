import KnotHolonomy.ProofExecution20261021.Task0304ActualCupCyclePairing
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory AlgebraicTopology
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularCup11
open KnotHolonomy.ProofExecution20261021.Task0304ActualH1CocycleRepresentative
open KnotHolonomy.ProofExecution20261021.Task0304ActualH1CohomologyEvaluation
open KnotHolonomy.ProofExecution20261021.Task0304ActualCupCyclePairing
universe u

open private linear_functional_factors_of_kernel_le
  from KnotHolonomy.ProofExecution20261021.Task0304ActualH1CohomologyEvaluation

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualCupFillingRankBound

private theorem same_evaluation_difference_coboundary
    (X : Type u) [TopologicalSpace X] (ell : H1Q X →ₗ[ℚ] ℚ)
    (a p : Cochain X 1)
    (ha : a.comp ((actualChains X).iCycles 1).hom = ell.comp ((actualChains X).homologyπ 1).hom)
    (hp : p.comp ((actualChains X).iCycles 1).hom = ell.comp ((actualChains X).homologyπ 1).hom) :
    ∃ gamma : Cochain X 0, gamma.comp ((actualChains X).d 1 0).hom = a-p := by
  have hzero : (a-p).comp ((actualChains X).iCycles 1).hom =
      (0 : H1Q X →ₗ[ℚ] ℚ).comp ((actualChains X).homologyπ 1).hom := by
    ext z
    change a (((actualChains X).iCycles 1).hom z) -
      p (((actualChains X).iCycles 1).hom z) = 0
    have h1 := LinearMap.congr_fun ha z
    have h2 := LinearMap.congr_fun hp z
    change a (((actualChains X).iCycles 1).hom z) =
      ell (((actualChains X).homologyπ 1).hom z) at h1
    change p (((actualChains X).iCycles 1).hom z) =
      ell (((actualChains X).homologyπ 1).hom z) at h2
    exact sub_eq_zero.mpr (h1.trans h2.symm)
  exact (actual_h1_evaluation_zero_iff_coboundary X 0 (a-p) hzero).1 rfl

/-- A nonzero actual cup value on an actual boundary-filling two-cycle forces
rank at most one for the SAME actual singular H1 map. The cycle, filling and
ambient space are inputs; no geometric W or perfect surface pairing is asserted. -/
theorem actual_cup_filling_h1_image_finrank_le_one
    (Sigma W : Type u) [TopologicalSpace Sigma] [TopologicalSpace W]
    [FiniteDimensional ℚ (H1Q Sigma)] (b : C(Sigma,W))
    (hdim : Module.finrank ℚ (H1Q Sigma) ≤ 2) :
    let F := ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}).map
      (TopCat.ofHom b)
    let J := (H1Functor.map (TopCat.ofHom b)).hom
    ∀ (ellA ellB : H1Q Sigma →ₗ[ℚ] ℚ) (a1 a2 : Cochain Sigma 1),
      a1.comp ((actualChains Sigma).iCycles 1).hom =
        ellA.comp ((actualChains Sigma).homologyπ 1).hom →
      a2.comp ((actualChains Sigma).iCycles 1).hom =
        ellB.comp ((actualChains Sigma).homologyπ 1).hom →
      ∀ c : (actualChains Sigma).X 2,
        ((actualChains Sigma).d 2 1).hom c = 0 →
        actualCup11 Sigma a1 a2 c ≠ 0 →
        ∀ d : (actualChains W).X 3,
          (F.f 2).hom c = ((actualChains W).d 3 2).hom d →
          Module.finrank ℚ (LinearMap.range J) ≤ 1 := by
  let F := ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}).map
    (TopCat.ofHom b)
  let J : H1Q Sigma →ₗ[ℚ] H1Q W := (H1Functor.map (TopCat.ofHom b)).hom
  dsimp only
  intro ellA ellB a1 a2 hrepA hrepB c hc hnonzero d hfill
  by_contra hbad
  have htwo : 2 ≤ Module.finrank ℚ (LinearMap.range J) :=
    Nat.succ_le_of_lt (lt_of_not_ge hbad)
  have hdimJ : Module.finrank ℚ (H1Q Sigma) ≤ Module.finrank ℚ (LinearMap.range J) :=
    hdim.trans htwo
  have hdisjoint : Disjoint (⊤ : Submodule ℚ (H1Q Sigma)) (LinearMap.ker J) :=
    Submodule.disjoint_ker_of_finrank_le J (by
      have htop : (⊤ : Submodule ℚ (H1Q Sigma)).map J = LinearMap.range J :=
        Submodule.map_top J
      rw [htop,_root_.finrank_top]
      exact hdimJ)
  have hker : LinearMap.ker J = ⊥ := by simpa using hdisjoint
  obtain ⟨LA,hLA⟩ := linear_functional_factors_of_kernel_le J ellA (by
    rw [hker]
    exact bot_le)
  obtain ⟨LB,hLB⟩ := linear_functional_factors_of_kernel_le J ellB (by
    rw [hker]
    exact bot_le)
  obtain ⟨p,hp,hprep⟩ := actual_h1_functional_cocycle_representative W LA
  obtain ⟨q,hq,hqrep⟩ := actual_h1_functional_cocycle_representative W LB
  have hPullA := actual_h1_cocycle_representative_pullback Sigma W b LA p hp hprep
  have hPullB := actual_h1_cocycle_representative_pullback Sigma W b LB q hq hqrep
  let pS : Cochain Sigma 1 := p.comp (F.f 1).hom
  let qS : Cochain Sigma 1 := q.comp (F.f 1).hom
  have hpS : pS.comp ((actualChains Sigma).d 2 1).hom = 0 := hPullA.1
  have hqS : qS.comp ((actualChains Sigma).d 2 1).hom = 0 := hPullB.1
  have hpSrep : pS.comp ((actualChains Sigma).iCycles 1).hom =
      ellA.comp ((actualChains Sigma).homologyπ 1).hom := by
    calc
      _ = (LA.comp J).comp ((actualChains Sigma).homologyπ 1).hom := hPullA.2
      _ = _ := congrArg
        (fun L : H1Q Sigma →ₗ[ℚ] ℚ => L.comp ((actualChains Sigma).homologyπ 1).hom) hLA
  have hqSrep : qS.comp ((actualChains Sigma).iCycles 1).hom =
      ellB.comp ((actualChains Sigma).homologyπ 1).hom := by
    calc
      _ = (LB.comp J).comp ((actualChains Sigma).homologyπ 1).hom := hPullB.2
      _ = _ := congrArg
        (fun L : H1Q Sigma →ₗ[ℚ] ℚ => L.comp ((actualChains Sigma).homologyπ 1).hom) hLB
  obtain ⟨gamma,hgamma⟩ := same_evaluation_difference_coboundary Sigma ellA a1 pS hrepA hpSrep
  obtain ⟨delta,hdelta⟩ := same_evaluation_difference_coboundary Sigma ellB a2 qS hrepB hqSrep
  have hplusA : pS + gamma.comp ((actualChains Sigma).d 1 0).hom = a1 := by
    ext x
    have h := LinearMap.congr_fun hgamma x
    change gamma (((actualChains Sigma).d 1 0).hom x) = a1 x-pS x at h
    change pS x + gamma (((actualChains Sigma).d 1 0).hom x) = a1 x
    linear_combination h
  have hplusB : qS + delta.comp ((actualChains Sigma).d 1 0).hom = a2 := by
    ext x
    have h := LinearMap.congr_fun hdelta x
    change delta (((actualChains Sigma).d 1 0).hom x) = a2 x-qS x at h
    change qS x + delta (((actualChains Sigma).d 1 0).hom x) = a2 x
    linear_combination h
  have hsame := actualCup11_cycle_coboundary_invariant Sigma pS qS hpS hqS gamma delta c hc
  rw [hplusA,hplusB] at hsame
  have hnat : actualCup11 W p q ((F.f 2).hom c) = actualCup11 Sigma pS qS c :=
    LinearMap.congr_fun (actualCup11_naturality Sigma W b p q) c
  have hstokes := LinearMap.congr_fun (actualCup11_cocycle W p q hp hq) d
  change actualCup11 W p q (((actualChains W).d 3 2).hom d) = 0 at hstokes
  rw [hfill] at hnat
  exact hnonzero (hsame.trans (hnat.symm.trans hstokes))

end KnotHolonomy.ProofExecution20261021.Task0304ActualCupFillingRankBound
