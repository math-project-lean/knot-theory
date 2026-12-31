import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.LinearPMap

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SamePairedDiracGraphChiralInvolution

universe u v

open Set
open Submodule
open LinearMap
open scoped InnerProductSpace
open scoped NNReal

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B532:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_19e64d4b6518_B532_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B532" then
    IO.FS.withFile "B532_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

theorem original_same_paired_dirac_graph_chirality_and_square_intertwining :
    ∀ (SP : Type u) (SM : Type v)
      [NormedAddCommGroup SP] [InnerProductSpace ℂ SP]
      [NormedAddCommGroup SM] [InnerProductSpace ℂ SM],
      let H := WithLp 2 (SP × SM);
      ∃ Γ : H ≃ₗᵢ[ℂ] H,
        (∀ x : H, WithLp.ofLp (Γ x) = ((WithLp.ofLp x).1, -(WithLp.ofLp x).2)) ∧
        (∀ x : H, Γ (Γ x) = x) ∧
        (∀ x y : H, inner ℂ (Γ x) y = inner ℂ x (Γ y)) ∧
        ∀ (TP : SP →ₗ.[ℂ] SM) (TM : SM →ₗ.[ℂ] SP) (D : H →ₗ.[ℂ] H),
          (∀ x y : H, (x,y) ∈ D.graph ↔
            ((WithLp.ofLp x).1,(WithLp.ofLp y).2) ∈ TP.graph ∧
            ((WithLp.ofLp x).2,(WithLp.ofLp y).1) ∈ TM.graph) →
          (∀ x y : H, (x,y) ∈ D.graph ↔ (Γ x,-Γ y) ∈ D.graph) ∧
          ∀ (P : H →ₗ.[ℂ] H),
            (∀ x y : H, (x,y) ∈ P.graph ↔ ∃ z : H, (x,z) ∈ D.graph ∧ (z,y) ∈ D.graph) →
            ∀ x y : H, (x,y) ∈ P.graph ↔ (Γ x,Γ y) ∈ P.graph := by
  intro SP SM _ _ _ _
  let H := WithLp 2 (SP × SM)
  let paired : (SP × SM) ≃ₗ[ℂ] SP × SM :=
    (LinearEquiv.refl ℂ SP).prodCongr (LinearEquiv.neg ℂ (M := SM))
  let signMap : H ≃ₗ[ℂ] H := paired.withLpCongr 2
  have signValue (x : H) :
      WithLp.ofLp (signMap x) = ((WithLp.ofLp x).1, -(WithLp.ofLp x).2) := by
    change paired (WithLp.ofLp x) = _
    simp [paired]
  let Γ : H ≃ₗᵢ[ℂ] H :=
    { toLinearEquiv := signMap
      norm_map' := by
        intro x
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        change ‖(WithLp.ofLp (signMap x)).1‖ ^ 2 + ‖(WithLp.ofLp (signMap x)).2‖ ^ 2 =
          ‖(WithLp.ofLp x).1‖ ^ 2 + ‖(WithLp.ofLp x).2‖ ^ 2
        rw [signValue x]
        simp only [norm_neg] }
  have chiralityValue (x : H) :
      WithLp.ofLp (Γ x) = ((WithLp.ofLp x).1, -(WithLp.ofLp x).2) := signValue x
  have chiralityInvolution (x : H) : Γ (Γ x) = x := by
    apply WithLp.ofLp_injective 2
    rw [chiralityValue (Γ x), chiralityValue x]
    simp only [neg_neg]
  have chiralityInner (x y : H) : inner ℂ (Γ x) y = inner ℂ x (Γ y) := by
    have h := Γ.inner_map_map x (Γ y)
    rwa [chiralityInvolution y] at h
  refine ⟨Γ, chiralityValue, chiralityInvolution, chiralityInner, ?_⟩
  run_tac do
    liftM (recordBoundary "CHIRALITY_ISOMETRY_AND_INVOLUTION")
  intro TP TM D hD
  have anticommute (x y : H) (h : (x,y) ∈ D.graph) : (Γ x,-Γ y) ∈ D.graph := by
    obtain ⟨hPlus, hMinus⟩ := (hD x y).mp h
    have negValue : WithLp.ofLp (-Γ y) = (-(WithLp.ofLp y).1, (WithLp.ofLp y).2) := by
      rw [WithLp.ofLp_neg, chiralityValue y]
      change (-(WithLp.ofLp y).1, -(-(WithLp.ofLp y).2)) = _
      rw [neg_neg]
    apply (hD (Γ x) (-Γ y)).mpr
    rw [chiralityValue x, negValue]
    exact ⟨hPlus, TM.graph.neg_mem hMinus⟩
  have negChiralityInvolution (y : H) : -Γ (-Γ y) = y := by
    rw [map_neg, neg_neg, chiralityInvolution]
  refine ⟨?_, ?_⟩
  · intro x y
    exact ⟨anticommute x y, fun h => by
      simpa only [chiralityInvolution, negChiralityInvolution] using anticommute (Γ x) (-Γ y) h⟩
  run_tac do
    liftM (recordBoundary "DIRAC_GRAPH_ANTICOMMUTES")
  intro P hP
  have commute (x y : H) (h : (x,y) ∈ P.graph) : (Γ x,Γ y) ∈ P.graph := by
    obtain ⟨z, hxz, hzy⟩ := (hP x y).mp h
    have secondEdge := D.graph.neg_mem (anticommute z y hzy)
    have cancelOutput := congrArg (fun w : H => (-Γ z,w) ∈ D.graph) (neg_neg (Γ y))
    exact (hP (Γ x) (Γ y)).mpr
      ⟨-Γ z, anticommute x z hxz, cancelOutput.mp secondEdge⟩
  intro x y
  exact ⟨commute x y, fun h => by
    simpa only [chiralityInvolution] using commute (Γ x) (Γ y) h⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.SamePairedDiracGraphChiralInvolution
