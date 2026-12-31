import KnotHolonomy.ProofExecution20261113.CompactImaginaryResolventOfSelfAdjointGraph
import KnotHolonomy.ProofExecution20261113.CompactProjectionOfClosedOperatorGraph
import KnotHolonomy.ProofExecution20261113.PairedChiralCompactInclusionFromSubsequences
import KnotHolonomy.ProofExecution20261113.OffDiagonalBlockOfSameActualChiralAdjoints

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.CompactResolventsOfSameOriginalPairedDiracGraph

universe u

open Set Filter Function Submodule
open scoped _root_.Topology InnerProductSpace ENNReal

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B453:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "SAME_PAIRED_BLOCK_PARAMETERIZATION_START"

private theorem same_paired_block_parameterization
    {HP HM SP SM : Type u}
    [NormedAddCommGroup HP] [NormedSpace ℂ HP]
    [NormedAddCommGroup HM] [NormedSpace ℂ HM]
    [NormedAddCommGroup SP] [NormedSpace ℂ SP]
    [NormedAddCommGroup SM] [NormedSpace ℂ SM]
    (iP : HP →L[ℂ] SP) (iM : HM →L[ℂ] SM) (FP : HP →L[ℂ] SM) (FM : HM →L[ℂ] SP)
    (GP : Submodule ℂ (SP × SM)) (GM : Submodule ℂ (SM × SP))
    (G : Submodule ℂ (WithLp 2 (SP × SM) × WithLp 2 (SP × SM)))
    (hGP : ∀ s t, (s, t) ∈ GP ↔ ∃ p : HP, iP p = s ∧ FP p = t)
    (hGM : ∀ s t, (s, t) ∈ GM ↔ ∃ m : HM, iM m = s ∧ FM m = t)
    (hCross : ∀ x y : WithLp 2 (SP × SM), (x,y) ∈ G ↔
      ((WithLp.ofLp x).1,(WithLp.ofLp y).2) ∈ GP ∧
      ((WithLp.ofLp x).2,(WithLp.ofLp y).1) ∈ GM)
    (i : WithLp 2 (HP × HM) →L[ℂ] WithLp 2 (SP × SM))
    (iPInj : Function.Injective iP) (iMInj : Function.Injective iM)
    (hi : ∀ z, WithLp.ofLp (i z) = (iP (WithLp.ofLp z).1, iM (WithLp.ofLp z).2)) :
    ∃ A : WithLp 2 (HP × HM) →L[ℂ] WithLp 2 (SP × SM),
      (∀ z, WithLp.ofLp (A z) = (FM (WithLp.ofLp z).2, FP (WithLp.ofLp z).1)) ∧
      Function.Injective i ∧
      (∀ z, (i z, A z) ∈ G) ∧
      (∀ w : G, ∃ z, (w : WithLp 2 (SP × SM) × WithLp 2 (SP × SM)) = (i z, A z)) := by
  let V := WithLp 2 (HP × HM)
  let H := WithLp 2 (SP × SM)
  let toBlock := WithLp.prodContinuousLinearEquiv 2 ℂ SP SM
  let A : V →L[ℂ] H := toBlock.symm.toContinuousLinearMap.comp
    ((FM.comp (WithLp.sndL 2 ℂ HP HM)).prod (FP.comp (WithLp.fstL 2 ℂ HP HM)))
  have hA (z : V) :
      WithLp.ofLp (A z) = (FM (WithLp.ofLp z).2, FP (WithLp.ofLp z).1) := rfl
  refine ⟨A, hA, ?_, ?_, ?_⟩
  · intro x y hxy
    have hp := congrArg (fun q : H => (WithLp.ofLp q).1) hxy
    have hm := congrArg (fun q : H => (WithLp.ofLp q).2) hxy
    simp only [hi] at hp hm
    exact WithLp.ofLp_injective 2 (Prod.ext (iPInj hp) (iMInj hm))
  · intro z
    apply (hCross (i z) (A z)).2
    rw [hi z, hA z]
    exact ⟨(hGP _ _).2 ⟨(WithLp.ofLp z).1, rfl, rfl⟩,
      (hGM _ _).2 ⟨(WithLp.ofLp z).2, rfl, rfl⟩⟩
  · intro w
    obtain ⟨hP, hM⟩ := (hCross w.1.1 w.1.2).1 w.2
    obtain ⟨p, hp, hpF⟩ := (hGP _ _).1 hP
    obtain ⟨m, hm, hmF⟩ := (hGM _ _).1 hM
    let z : V := WithLp.toLp 2 (p, m)
    refine ⟨z, Prod.ext ?_ ?_⟩
    · apply WithLp.ofLp_injective 2
      symm
      rw [hi z]
      exact Prod.ext hp hm
    · apply WithLp.ofLp_injective 2
      symm
      rw [hA z]
      exact Prod.ext hmF hpF

run_cmd recordBoundary "SAME_PAIRED_BLOCK_PARAMETERIZATION_END"
run_cmd recordBoundary "PUBLIC_SAME_BLOCK_AND_BOTH_RESOLVENTS_START"

theorem original_same_chiral_adjoint_pair_has_paired_graph_and_compact_resolvents :
∀ (HP HM SP SM : Type u)
    [NormedAddCommGroup HP] [NormedSpace ℂ HP] [CompleteSpace HP]
    [NormedAddCommGroup HM] [NormedSpace ℂ HM] [CompleteSpace HM]
    [NormedAddCommGroup SP] [InnerProductSpace ℂ SP] [CompleteSpace SP]
    [NormedAddCommGroup SM] [InnerProductSpace ℂ SM] [CompleteSpace SM],
  ∀ (iP : HP →L[ℂ] SP) (iM : HM →L[ℂ] SM) (FP : HP →L[ℂ] SM) (FM : HM →L[ℂ] SP)
    (TP : SP →ₗ.[ℂ] SM) (TM : SM →ₗ.[ℂ] SP),
    Function.Injective iP → Function.Injective iM →
    Dense (TP.domain : Set SP) → Dense (TM.domain : Set SM) →
    IsClosed (TP.graph : Set (SP × SM)) → IsClosed (TM.graph : Set (SM × SP)) →
    TP.adjoint = TM → TM.adjoint = TP →
    (∀ (s : SP) (t : SM), (s,t) ∈ TP.graph ↔ ∃ x : HP, iP x = s ∧ FP x = t) →
    (∀ (s : SM) (t : SP), (s,t) ∈ TM.graph ↔ ∃ x : HM, iM x = s ∧ FM x = t) →
    (∀ x : ℕ → HP, (∀ n, ‖x n‖ ≤ 1) →
      ∃ (y : SP) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun n => iP (x (φ n))) atTop (𝓝 y)) →
    (∀ x : ℕ → HM, (∀ n, ‖x n‖ ≤ 1) →
      ∃ (y : SM) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun n => iM (x (φ n))) atTop (𝓝 y)) →
    let H := WithLp 2 (SP × SM);
    let V := WithLp 2 (HP × HM);
    ∃ (D : H →ₗ.[ℂ] H) (i A : V →L[ℂ] H),
      (∀ x : H, x ∈ D.domain ↔ (WithLp.ofLp x).1 ∈ TP.domain ∧ (WithLp.ofLp x).2 ∈ TM.domain) ∧
      (∀ x y : H, (x,y) ∈ D.graph ↔
        ((WithLp.ofLp x).1,(WithLp.ofLp y).2) ∈ TP.graph ∧
        ((WithLp.ofLp x).2,(WithLp.ofLp y).1) ∈ TM.graph) ∧
      Dense (D.domain : Set H) ∧ IsClosed (D.graph : Set (H × H)) ∧ D.adjoint = D ∧
      (∀ (coreP : Set (SP × SM)) (coreM : Set (SM × SP)),
        closure coreP = (TP.graph : Set (SP × SM)) → closure coreM = (TM.graph : Set (SM × SP)) →
        closure { z : H × H |
          ((WithLp.ofLp z.1).1,(WithLp.ofLp z.2).2) ∈ coreP ∧
          ((WithLp.ofLp z.1).2,(WithLp.ofLp z.2).1) ∈ coreM } = (D.graph : Set (H × H))) ∧
      (∀ z : V, WithLp.ofLp (i z) = (iP (WithLp.ofLp z).1,iM (WithLp.ofLp z).2) ∧
        WithLp.ofLp (A z) = (FM (WithLp.ofLp z).2,FP (WithLp.ofLp z).1)) ∧
      IsCompactOperator i ∧
      let G := D.graph;
      let j : G →L[ℂ] H := (ContinuousLinearMap.fst ℂ H H).comp G.subtypeL;
      let F : G →L[ℂ] H := (ContinuousLinearMap.snd ℂ H H).comp G.subtypeL;
      ∃ e : V ≃L[ℂ] G,
        (∀ z : V, (e z : H × H) = (i z,A z)) ∧
        j = i.comp e.symm.toContinuousLinearMap ∧ IsCompactOperator j ∧
        ∀ a : ℂ, a = Complex.I ∨ a = -Complex.I →
      ∃ (S : H →L[ℂ] G) (R : H →L[ℂ] H),
        (∀ x : H, F (S x) + a • j (S x) = x) ∧
        (∀ w : G, S (F w + a • j w) = w) ∧
        (∀ x : H, ‖S x‖ ≤ ‖x‖) ∧
        R = j.comp S ∧ IsCompactOperator R ∧
        (∀ x : H, (R x, x - a • R x) ∈ D.graph) ∧
        (∀ x : H, ‖R x‖ ≤ ‖x‖) := by
  intro HP HM SP SM _ _ _ _ _ _ _ _ _ _ _ _ iP iM FP FM TP TM
    hiP hiM hDenseP hDenseM hClosedP hClosedM hAdjP hAdjM hGP hGM hSubP hSubM
  dsimp only
  obtain ⟨D, hDom, hCross, hDense, hClosed, hAdj, hCore⟩ :=
    OffDiagonalBlockOfSameActualChiralAdjoints.original_dense_closed_chiral_adjoint_pair_has_same_self_adjoint_block
      SP SM TP TM hDenseP hDenseM hClosedP hClosedM hAdjP hAdjM
  obtain ⟨i, hCompactI, hi⟩ :=
    PairedChiralCompactInclusionFromSubsequences.original_two_bounded_chiral_subsequence_inclusions_give_actual_compact_block
      HP HM SP SM iP iM
      (fun x hx => by
        obtain ⟨y, s, hs, hy⟩ := hSubP x hx
        exact ⟨s, y, hs, hy⟩)
      (fun x hx => by
        obtain ⟨y, s, hs, hy⟩ := hSubM x hx
        exact ⟨s, y, hs, hy⟩)
  obtain ⟨A, hA, hiInj, hToGraph, hFromGraph⟩ :=
    same_paired_block_parameterization iP iM FP FM TP.graph TM.graph D.graph hGP hGM
      hCross i hiP hiM hi
  let V := WithLp 2 (HP × HM)
  let H := WithLp 2 (SP × SM)
  obtain ⟨e, he, hj, hCompactJ⟩ :=
    CompactProjectionOfClosedOperatorGraph.original_completed_domain_parameterization_gives_compact_graph_projection
      V H D.graph hClosed i A hiInj hToGraph hFromGraph hCompactI
  refine ⟨D, i, A, hDom, hCross, hDense, hClosed, hAdj, hCore,
    fun z => ⟨hi z, hA z⟩, hCompactI, e, he, hj, hCompactJ, ?_⟩
  exact CompactImaginaryResolventOfSelfAdjointGraph.original_imaginary_shifts_closed_self_adjoint_graph_compact_resolvents
    H D hDense hClosed hAdj hCompactJ

run_cmd recordBoundary "PUBLIC_SAME_BLOCK_AND_BOTH_RESOLVENTS_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.CompactResolventsOfSameOriginalPairedDiracGraph
