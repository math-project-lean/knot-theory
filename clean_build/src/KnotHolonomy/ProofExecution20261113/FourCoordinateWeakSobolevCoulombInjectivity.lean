import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakSobolevGraph
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakCoulombUniqueness

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open Set
open scoped Topology
open scoped MeasureTheory
open scoped ContDiff
open scoped ENNReal
open scoped BigOperators
open scoped Matrix
open Filter

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option linter.ambiguousOpen false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateWeakSobolevCoulombInjectivity

private abbrev volume4 : Measure E4 := volume

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B380:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private theorem integrate_three_sums (f : Fin 4 → Fin 4 → Fin 4 → E4 → ℝ)
    (hf : ∀ a j i : Fin 4, Integrable (f a j i) volume4) :
    Integrable (fun x : E4 => ∑ a : Fin 4, ∑ j : Fin 4, ∑ i : Fin 4, f a j i x) volume4 ∧
      (∫ x : E4, ∑ a : Fin 4, ∑ j : Fin 4, ∑ i : Fin 4, f a j i x ∂volume4) =
        ∑ a : Fin 4, ∑ j : Fin 4, ∑ i : Fin 4, ∫ x : E4, f a j i x ∂volume4 := by
  have hInner (a j : Fin 4) : Integrable (fun x => ∑ i : Fin 4, f a j i x) volume4 :=
    integrable_finsetSum Finset.univ (fun i _ => hf a j i)
  have hMiddle (a : Fin 4) :
      Integrable (fun x => ∑ j : Fin 4, ∑ i : Fin 4, f a j i x) volume4 :=
    integrable_finsetSum Finset.univ (fun j _ => hInner a j)
  refine ⟨integrable_finsetSum Finset.univ (fun a _ => hMiddle a), ?_⟩
  rw [integral_finsetSum Finset.univ (fun a _ => hMiddle a)]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum Finset.univ (fun j _ => hInner a j)]
  apply Finset.sum_congr rfl
  intro j _
  exact integral_finsetSum Finset.univ (fun i _ => hf a j i)

private theorem reverse_three_sums (f : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ j : Fin 4, ∑ i : Fin 4, f a j i) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ a : Fin 4, f a j i := calc
  _ = ∑ j : Fin 4, ∑ a : Fin 4, ∑ i : Fin 4, f a j i := Finset.sum_comm
  _ = ∑ j : Fin 4, ∑ i : Fin 4, ∑ a : Fin 4, f a j i :=
    Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  _ = _ := Finset.sum_comm

run_cmd recordBoundary "FINITE_TEST_INTEGRALS_AND_INDEX_ORDER_END"

theorem original_weak_sobolev_coulomb_green_and_injective :
    let μ : Measure E4 := volume;
      let S := fun (ξ : Fin 4 → ℝ) =>
        (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
           -ξ 1,  ξ 0, -ξ 3,  ξ 2;
           -ξ 2,  ξ 3,  ξ 0, -ξ 1;
           -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Matrix (Fin 4) (Fin 4) ℝ);
      let A := fun k : Fin 4 => S (Pi.single k (1 : ℝ));
      let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
      let R := fun (ψ : Fin 4 → E4 → ℝ) (i : Fin 4) (x : E4) =>
        ∑ j : Fin 4, ∑ a : Fin 4, A j a i * D (ψ a) j x;
      ∀ (p p' : ENNReal) (r : ℝ) (r' : ENNReal)
        [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ r')]
        [ENNReal.HolderConjugate p p'] [ENNReal.HolderConjugate (ENNReal.ofReal r) r'],
        1 < r →
        let X := FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph
          p p' (ENNReal.ofReal r) r';
        let U := fun (w : X) => (WithLp.ofLp w.1).1;
        let J := fun (w : X) => (WithLp.ofLp w.1).2;
        let Lw := fun (w : X) (a : Fin 4) (x : E4) =>
          ∑ j : Fin 4, ∑ i : Fin 4, A j a i * J w j i x;
        (∀ (w : X) (ψ : Fin 4 → E4 → ℝ),
          (∀ a : Fin 4, ContDiff ℝ ∞ (ψ a)) → (∀ a : Fin 4, HasCompactSupport (ψ a)) →
          Integrable (fun x : E4 => ∑ a : Fin 4, Lw w a x * ψ a x) μ ∧
          Integrable (fun x : E4 => ∑ i : Fin 4, U w i x * R ψ i x) μ ∧
          (∫ x : E4, ∑ a : Fin 4, Lw w a x * ψ a x ∂μ) =
            -(∫ x : E4, ∑ i : Fin 4, U w i x * R ψ i x ∂μ)) ∧
        ∀ u v : X, (∀ a : Fin 4, Lw u a =ᵐ[μ] Lw v a) → u = v := by
  intro μ S A D R p p' r r' hp hp' hr hr' hpp hrr hrPos X U J Lw
  have hGreen (w : X) (ψ : Fin 4 → E4 → ℝ)
      (hψ : ∀ a : Fin 4, ContDiff ℝ ∞ (ψ a))
      (hCompact : ∀ a : Fin 4, HasCompactSupport (ψ a)) :
      Integrable (fun x : E4 => ∑ a : Fin 4, Lw w a x * ψ a x) μ ∧
      Integrable (fun x : E4 => ∑ i : Fin 4, U w i x * R ψ i x) μ ∧
      (∫ x : E4, ∑ a : Fin 4, Lw w a x * ψ a x ∂μ) =
        -(∫ x : E4, ∑ i : Fin 4, U w i x * R ψ i x ∂μ) := by
    have hScalar :=
      (FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph_value
        p p' (ENNReal.ofReal r) r' w.1).mp w.2
    let left (a j i : Fin 4) (x : E4) := A j a i * (J w j i x * ψ a x)
    let right (i j a : Fin 4) (x : E4) := A j a i * (U w i x * D (ψ a) j x)
    have hLeft (a j i : Fin 4) : Integrable (left a j i) volume4 :=
      (hScalar i j (ψ a) (hψ a) (hCompact a)).1.const_mul (A j a i)
    have hRight (i j a : Fin 4) : Integrable (right i j a) volume4 :=
      (hScalar i j (ψ a) (hψ a) (hCompact a)).2.1.const_mul (A j a i)
    have hPart (a j i : Fin 4) :
        (∫ x : E4, left a j i x ∂volume4) = -(∫ x : E4, right i j a x ∂volume4) := by
      have h0 : (∫ x : E4, J w j i x * ψ a x ∂volume4) =
          -(∫ x : E4, U w i x * D (ψ a) j x ∂volume4) :=
        (hScalar i j (ψ a) (hψ a) (hCompact a)).2.2
      simp only [left, right, integral_const_mul, h0, mul_neg]
    have hLeftForm : (fun x : E4 => ∑ a : Fin 4, Lw w a x * ψ a x) =
        fun x => ∑ a : Fin 4, ∑ j : Fin 4, ∑ i : Fin 4, left a j i x := by
      funext x
      simp only [Lw, left, Finset.sum_mul, mul_assoc]
    have hRightForm : (fun x : E4 => ∑ i : Fin 4, U w i x * R ψ i x) =
        fun x => ∑ i : Fin 4, ∑ j : Fin 4, ∑ a : Fin 4, right i j a x := by
      funext x
      simp only [R, right, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_congr rfl (fun a _ => mul_left_comm _ _ _)
    have hLeftTotal := integrate_three_sums left hLeft
    have hRightTotal := integrate_three_sums right hRight
    rw [hLeftForm, hRightForm]
    refine ⟨hLeftTotal.1, hRightTotal.1, ?_⟩
    calc
      (∫ x : E4, ∑ a : Fin 4, ∑ j : Fin 4, ∑ i : Fin 4, left a j i x ∂volume4)
          = ∑ a : Fin 4, ∑ j : Fin 4, ∑ i : Fin 4, ∫ x : E4, left a j i x ∂volume4 :=
        hLeftTotal.2
      _ = ∑ a : Fin 4, ∑ j : Fin 4, ∑ i : Fin 4, -(∫ x : E4, right i j a x ∂volume4) :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl
          (fun j _ => Finset.sum_congr rfl (fun i _ => hPart a j i)))
      _ = -(∑ i : Fin 4, ∑ j : Fin 4, ∑ a : Fin 4, ∫ x : E4, right i j a x ∂volume4) := by
        simp only [Finset.sum_neg_distrib]
        exact congrArg Neg.neg (reverse_three_sums
          (fun a j i => ∫ x : E4, right i j a x ∂volume4))
      _ = -(∫ x : E4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ a : Fin 4, right i j a x ∂volume4) :=
        congrArg Neg.neg hRightTotal.2.symm
  refine ⟨hGreen, ?_⟩
  intro u v huv
  have hTests (ψ : Fin 4 → E4 → ℝ) (hψ : ∀ a : Fin 4, ContDiff ℝ ∞ (ψ a))
      (hCompact : ∀ a : Fin 4, HasCompactSupport (ψ a)) :
      (∫ x : E4, ∑ i : Fin 4, U u i x * R ψ i x ∂μ) =
        ∫ x : E4, ∑ i : Fin 4, U v i x * R ψ i x ∂μ := by
    have hAll : ∀ᵐ x ∂μ, ∀ a : Fin 4, Lw u a x = Lw v a x := ae_all_iff.mpr huv
    have hPair : (fun x : E4 => ∑ a : Fin 4, Lw u a x * ψ a x) =ᵐ[μ]
        fun x => ∑ a : Fin 4, Lw v a x * ψ a x := by
      filter_upwards [hAll] with x hx
      exact Finset.sum_congr rfl (fun a _ => congrArg (fun y : ℝ => y * ψ a x) (hx a))
    have hU := (hGreen u ψ hψ hCompact).2.2
    have hV := (hGreen v ψ hψ hCompact).2.2
    exact neg_injective (hU.symm.trans ((integral_congr_ae hPair).trans hV))
  have hAE :=
    FourCoordinateWeakCoulombUniqueness.original_flat_coulomb_distribution_operator_injective
      r hrPos (fun i x => U u i x) (fun i x => U v i x)
      (fun i => ⟨Lp.memLp (U u i), Lp.memLp (U v i)⟩) hTests
  have hU : U u = U v := by
    funext i
    exact Lp.ext (hAE i)
  have hJ : J u = J v :=
    (FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph_closed_complete_unique
      p p' (ENNReal.ofReal r) r').2.2.2 u v hU
  apply Subtype.ext
  exact WithLp.ofLp_injective 1 (Prod.ext hU hJ)

run_cmd recordBoundary "EXACT_NEGATIVE_GREEN_AND_WHOLE_GRAPH_INJECTIVITY_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateWeakSobolevCoulombInjectivity
