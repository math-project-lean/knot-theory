import KnotHolonomy.ProofExecution20261113.SameEquivariantDiracHeatSupertrace
import KnotHolonomy.ProofExecution20261113.SamePairedDiracGraphChiralInvolution
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Data.ZMod.Basic

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.SamePairedNativeChiralityHeatCharacter

open Set Filter Function Module
open scoped NNReal Topology InnerProductSpace BigOperators

universe u v w z

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B543:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "SAME_PAIRED_CHIRAL_HEAT_CHARACTER"

set_option maxHeartbeats 1500000 in
theorem original_paired_dirac_actual_chirality_has_same_heat_and_character :
  ∀ (SP : Type u) (SM : Type v)
    [NormedAddCommGroup SP] [InnerProductSpace ℂ SP]
    [NormedAddCommGroup SM] [InnerProductSpace ℂ SM],
    let H := WithLp 2 (SP × SM);
    ∀ (completeH : CompleteSpace H),
    letI : CompleteSpace H := completeH;
    ∀ (I : Type w) (b : HilbertBasis I ℂ H) (ev : I → ℝ)
      (TP : SP →ₗ.[ℂ] SM) (TM : SM →ₗ.[ℂ] SP)
      (D P : H →ₗ.[ℂ] H) (HT : ℝ≥0 → H →L[ℂ] H),
    Dense (D.domain : Set H) → D.adjoint = D →
    (∀ x y : H, (x,y) ∈ D.graph ↔
      ((WithLp.ofLp x).1,(WithLp.ofLp y).2) ∈ TP.graph ∧
      ((WithLp.ofLp x).2,(WithLp.ofLp y).1) ∈ TM.graph) →
    (∀ x y : H, (x,y) ∈ P.graph ↔ ∃ z : H, (x,z) ∈ D.graph ∧ (z,y) ∈ D.graph) →
    (∀ x y : H, (x,y) ∈ P.graph ↔
      ∀ i : I, b.repr y i = (ev i : ℂ) ^ 2 * b.repr x i) →
    (∀ (t : ℝ≥0) (x : H) (i : I), b.repr (HT t x) i =
      (Real.exp (-(t : ℝ) * (ev i) ^ 2) : ℂ) * b.repr x i) →
    ∀ C : ℝ, 0 ≤ C →
      (∀ R : ℝ, 0 ≤ R →
        Set.Finite {i : I | |ev i| ≤ R} ∧
        (Set.ncard {i : I | |ev i| ≤ R} : ℝ) ≤ C * (1 + R) ^ 4) →
      ∃ Γ : H ≃ₗᵢ[ℂ] H,
        (∀ x : H, WithLp.ofLp (Γ x) = ((WithLp.ofLp x).1, -(WithLp.ofLp x).2)) ∧
        (∀ x : H, Γ (Γ x) = x) ∧
        (∀ x y : H, inner ℂ (Γ x) y = inner ℂ x (Γ y)) ∧
        (∀ x y : H, (x,y) ∈ D.graph ↔ (Γ x,-Γ y) ∈ D.graph) ∧
        (∀ x y : H, (x,y) ∈ P.graph ↔ (Γ x,Γ y) ∈ P.graph) ∧
        (∃ (Vplus Vminus : Submodule ℂ H)
          (finitePlus : FiniteDimensional ℂ Vplus) (finiteMinus : FiniteDimensional ℂ Vminus)
          (Q : H →L[ℂ] H),
          letI : FiniteDimensional ℂ Vplus := finitePlus
          letI : FiniteDimensional ℂ Vminus := finiteMinus
          (∀ x : H, x ∈ Vplus ↔ (x,0) ∈ D.graph ∧ Γ x = x) ∧
          (∀ x : H, x ∈ Vminus ↔ (x,0) ∈ D.graph ∧ Γ x = -x) ∧
          (∀ (x : H) (i : I), b.repr (Q x) i = if ev i = 0 then b.repr x i else 0) ∧
          (∀ x : H, (Q x,0) ∈ D.graph) ∧
          (∀ x : H, (x,0) ∈ D.graph → Q x = x) ∧
          (∀ L : H →L[ℂ] H,
            (∀ x y : H, (x,y) ∈ D.graph → (L x,L y) ∈ D.graph) →
            (∀ x : H, L (Γ x) = Γ (L x)) →
            ∃ (Lp : Vplus →ₗ[ℂ] Vplus) (Lm : Vminus →ₗ[ℂ] Vminus),
              (∀ x : Vplus, (Lp x : H) = L (x : H)) ∧
              (∀ x : Vminus, (Lm x : H) = L (x : H)) ∧
              ∀ (J : Type z) (f : HilbertBasis J ℂ H),
                (∀ t : ℝ≥0, 0 < t →
                  Summable (fun k : J => ‖inner ℂ (f k) (Γ (L (HT t (f k))))‖) ∧
                  (∑' k : J, inner ℂ (f k) (Γ (L (HT t (f k))))) =
                    LinearMap.trace ℂ Vplus Lp - LinearMap.trace ℂ Vminus Lm) ∧
                Summable (fun k : J => ‖inner ℂ (f k) (Γ (L (Q (f k))))‖) ∧
                (∑' k : J, inner ℂ (f k) (Γ (L (Q (f k))))) =
                  LinearMap.trace ℂ Vplus Lp - LinearMap.trace ℂ Vminus Lm) ∧
          (∀ (ν : ℕ), 0 < ν → ∀ (U : H ≃ₗᵢ[ℂ] H) (core : Set (H × H)),
            closure core = (D.graph : Set (H × H)) →
            (∀ x y : H, (x,y) ∈ core → (U x,U y) ∈ core) →
            (∀ x : H, U (Γ x) = Γ (U x)) →
            (∀ x : H, ((fun z : H => U z)^[ν]) x = -x) →
            (∀ x : Vplus, (x : H) = 0) →
            ∃ ρ : Representation ℂ (Multiplicative (ZMod (2 * ν))) Vminus,
              (∀ (r : ℕ) (x : Vminus),
                (ρ (Multiplicative.ofAdd (r : ZMod (2 * ν))) x : H) =
                  ((fun z : H => U z)^[r]) (x : H)) ∧
              (∀ (g : Multiplicative (ZMod (2 * ν))) (x y : Vminus),
                inner ℂ (ρ g x) (ρ g y) = inner ℂ x y) ∧
              (∀ x : Vminus, ρ (Multiplicative.ofAdd (ν : ZMod (2 * ν))) x = -x) ∧
              LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (ν : ZMod (2 * ν)))) =
                -(Module.finrank ℂ Vminus : ℂ) ∧
              ∀ (J : Type z) (f : HilbertBasis J ℂ H) (r : ℕ) (t : ℝ≥0), 0 < t →
                Summable (fun k : J => ‖inner ℂ (f k)
                  (Γ (((fun z : H => U z)^[r]) (HT t (f k))))‖) ∧
                (∑' k : J, inner ℂ (f k) (Γ (((fun z : H => U z)^[r]) (HT t (f k))))) =
                  -LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (r : ZMod (2 * ν)))))) := by
  intro SP SM normSP innerSP normSM innerSM H completeH
  dsimp only
  intro I b ev TP TM D P HT hDense hAdj hPair hSquare hSpectral hHeat C hC hCount
  obtain ⟨Γ, hSigns, hInvolution, hSymmetric, hGraphs⟩ :=
    @SamePairedDiracGraphChiralInvolution.original_same_paired_dirac_graph_chirality_and_square_intertwining
      SP SM normSP innerSP normSM innerSM
  obtain ⟨hD, hP⟩ := hGraphs TP TM D hPair
  refine ⟨Γ, hSigns, hInvolution, hSymmetric, hD, hP P hSquare, ?_⟩
  exact @SameEquivariantDiracHeatSupertrace.original_same_cyclic_heat_supertrace_and_kernel_character.{max u v, w, z}
    H (inferInstanceAs (NormedAddCommGroup (WithLp 2 (SP × SM))))
    (inferInstanceAs (InnerProductSpace ℂ (WithLp 2 (SP × SM)))) completeH I b ev
    D P Γ HT hDense hAdj hInvolution hD hSquare hSpectral hHeat C hC hCount

run_cmd recordBoundary "SAME_PAIRED_CHIRAL_HEAT_CHARACTER_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.SamePairedNativeChiralityHeatCharacter
