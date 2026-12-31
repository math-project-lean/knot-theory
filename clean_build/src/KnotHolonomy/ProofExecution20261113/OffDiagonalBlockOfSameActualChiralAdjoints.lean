import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd


noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.OffDiagonalBlockOfSameActualChiralAdjoints

open Set Filter Function Submodule
open scoped _root_.Topology InnerProductSpace ENNReal

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B452:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_0619ff11e7ec_B452_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B452" then
    IO.FS.withFile "B452_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Direct (P M : Type u) := WithLp 2 (P × M)

section Hilbert

variable {P M : Type u} [NormedAddCommGroup P] [NormedAddCommGroup M]
  [InnerProductSpace ℂ P] [InnerProductSpace ℂ M]

private def blockDomain (TP : P →ₗ.[ℂ] M) (TM : M →ₗ.[ℂ] P) :
    Submodule ℂ (Direct P M) :=
  (TP.domain.prod TM.domain).comap (WithLp.linearEquiv 2 ℂ (P × M)).toLinearMap

private theorem blockDomain_mem (TP : P →ₗ.[ℂ] M) (TM : M →ₗ.[ℂ] P) (x : Direct P M) :
    x ∈ blockDomain TP TM ↔ (WithLp.ofLp x).1 ∈ TP.domain ∧ (WithLp.ofLp x).2 ∈ TM.domain :=
  Iff.rfl

private def blockOperator (TP : P →ₗ.[ℂ] M) (TM : M →ₗ.[ℂ] P) :
    Direct P M →ₗ.[ℂ] Direct P M where
  domain := blockDomain TP TM
  toFun :=
    let e := WithLp.linearEquiv 2 ℂ (P × M)
    let coords := e.toLinearMap.comp (blockDomain TP TM).subtype
    let fst := (LinearMap.fst ℂ P M).comp coords
    let snd := (LinearMap.snd ℂ P M).comp coords
    let fstDom := LinearMap.codRestrict TP.domain fst (fun x => ((blockDomain_mem TP TM x.1).mp x.2).1)
    let sndDom := LinearMap.codRestrict TM.domain snd (fun x => ((blockDomain_mem TP TM x.1).mp x.2).2)
    e.symm.toLinearMap.comp ((TM.toFun.comp sndDom).prod (TP.toFun.comp fstDom))

private theorem block_value (TP : P →ₗ.[ℂ] M) (TM : M →ₗ.[ℂ] P)
    (x : (blockOperator TP TM).domain) :
    blockOperator TP TM x = WithLp.toLp 2
      (TM ⟨(WithLp.ofLp x.1).2, ((blockDomain_mem TP TM x.1).mp x.2).2⟩,
       TP ⟨(WithLp.ofLp x.1).1, ((blockDomain_mem TP TM x.1).mp x.2).1⟩) :=
  rfl

private theorem graph_member {X Y : Type u}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (T : X →ₗ.[ℂ] Y) (x : X) (y : Y) :
    (x, y) ∈ T.graph ↔ ∃ hx : x ∈ T.domain, T ⟨x, hx⟩ = y := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨⟨z, hz⟩, hzx, hzy⟩
    change z = x at hzx
    subst x
    exact ⟨hz, hzy⟩
  · rintro ⟨hx, hxy⟩
    exact ⟨⟨x, hx⟩, rfl, hxy⟩

private theorem block_graph_member (TP : P →ₗ.[ℂ] M) (TM : M →ₗ.[ℂ] P)
    (x y : Direct P M) :
    (x, y) ∈ (blockOperator TP TM).graph ↔
      ((WithLp.ofLp x).1, (WithLp.ofLp y).2) ∈ TP.graph ∧
      ((WithLp.ofLp x).2, (WithLp.ofLp y).1) ∈ TM.graph := by
  rw [graph_member (blockOperator TP TM), graph_member TP, graph_member TM]
  constructor
  · rintro ⟨hx, rfl⟩
    rw [block_value]
    exact ⟨⟨((blockDomain_mem TP TM x).mp hx).1, rfl⟩,
      ⟨((blockDomain_mem TP TM x).mp hx).2, rfl⟩⟩
  · rintro ⟨⟨hp, hpVal⟩, ⟨hm, hmVal⟩⟩
    refine ⟨(blockDomain_mem TP TM x).mpr ⟨hp, hm⟩, ?_⟩
    rw [block_value]
    exact WithLp.ofLp_injective 2 (Prod.ext hmVal hpVal)

private theorem block_domain_dense {TP : P →ₗ.[ℂ] M} {TM : M →ₗ.[ℂ] P}
    (hP : Dense (TP.domain : Set P)) (hM : Dense (TM.domain : Set M)) :
    Dense ((blockOperator TP TM).domain : Set (Direct P M)) := by
  change Dense ((WithLp.ofLp : Direct P M → P × M) ⁻¹' ((TP.domain : Set P) ×ˢ (TM.domain : Set M)))
  exact (hP.prod hM).preimage (WithLp.homeomorphProd 2 P M).isOpenMap

run_cmd recordBoundary "BLOCK_DOMAIN_AND_GRAPH"

private theorem block_adjoint_graph {TP : P →ₗ.[ℂ] M} {TM : M →ₗ.[ℂ] P}
    (hAdjP : TP.graph.adjoint = TM.graph) (hAdjM : TM.graph.adjoint = TP.graph) :
    (blockOperator TP TM).graph.adjoint = (blockOperator TP TM).graph := by
  ext z
  obtain ⟨x, y⟩ := z
  rw [Submodule.mem_adjoint_iff, block_graph_member]
  constructor
  · intro h
    constructor
    · rw [← hAdjM, Submodule.mem_adjoint_iff]
      intro a b hab
      have hFull : (WithLp.toLp 2 ((0 : P), a), WithLp.toLp 2 (b, (0 : M))) ∈
          (blockOperator TP TM).graph :=
        (block_graph_member TP TM _ _).mpr ⟨TP.graph.zero_mem, hab⟩
      simpa only [WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_left, zero_add, add_zero]
        using h _ _ hFull
    · rw [← hAdjP, Submodule.mem_adjoint_iff]
      intro a b hab
      have hFull : (WithLp.toLp 2 (a, (0 : M)), WithLp.toLp 2 ((0 : P), b)) ∈
          (blockOperator TP TM).graph :=
        (block_graph_member TP TM _ _).mpr ⟨hab, TM.graph.zero_mem⟩
      simpa only [WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_left, zero_add, add_zero]
        using h _ _ hFull
  · rintro ⟨hp, hm⟩ a b hab
    rw [← hAdjM, Submodule.mem_adjoint_iff] at hp
    rw [← hAdjP, Submodule.mem_adjoint_iff] at hm
    obtain ⟨hap, ham⟩ := (block_graph_member TP TM a b).mp hab
    have hP : inner ℂ (WithLp.ofLp b).1 (WithLp.ofLp x).1 =
        inner ℂ (WithLp.ofLp a).2 (WithLp.ofLp y).2 :=
      sub_eq_zero.mp (hp _ _ ham)
    have hM : inner ℂ (WithLp.ofLp b).2 (WithLp.ofLp x).2 =
        inner ℂ (WithLp.ofLp a).1 (WithLp.ofLp y).1 :=
      sub_eq_zero.mp (hm _ _ hap)
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, hP, hM, add_comm, sub_self]

run_cmd recordBoundary "ADJOINT_GRAPH"

omit [InnerProductSpace ℂ P] [InnerProductSpace ℂ M] in
private def splitGraphs : (Direct P M × Direct P M) ≃ₜ (P × M) × (M × P) where
  toFun z :=
    (((WithLp.ofLp z.1).1, (WithLp.ofLp z.2).2),
      ((WithLp.ofLp z.1).2, (WithLp.ofLp z.2).1))
  invFun z :=
    (WithLp.toLp 2 (z.1.1, z.2.1), WithLp.toLp 2 (z.2.2, z.1.2))
  left_inv := by
    rintro ⟨x, y⟩
    change (WithLp.toLp 2 ((WithLp.ofLp x).1, (WithLp.ofLp x).2),
      WithLp.toLp 2 ((WithLp.ofLp y).1, (WithLp.ofLp y).2)) = (x, y)
    simp only [Prod.mk.eta, WithLp.toLp_ofLp]
  right_inv := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
    rfl
  continuous_toFun := by
    have hX : Continuous (fun z : Direct P M × Direct P M => WithLp.ofLp z.1) :=
      (WithLp.homeomorphProd 2 P M).continuous.comp continuous_fst
    have hY : Continuous (fun z : Direct P M × Direct P M => WithLp.ofLp z.2) :=
      (WithLp.homeomorphProd 2 P M).continuous.comp continuous_snd
    exact (hX.fst.prodMk hY.snd).prodMk (hX.snd.prodMk hY.fst)
  continuous_invFun :=
    ((WithLp.prod_continuous_toLp 2 P M).comp
      (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      ((WithLp.prod_continuous_toLp 2 P M).comp
        (continuous_snd.snd.prodMk continuous_fst.snd))

private theorem block_graph_preimage (TP : P →ₗ.[ℂ] M) (TM : M →ₗ.[ℂ] P) :
    splitGraphs ⁻¹' ((TP.graph : Set (P × M)) ×ˢ (TM.graph : Set (M × P))) =
      ((blockOperator TP TM).graph : Set (Direct P M × Direct P M)) := by
  ext z
  obtain ⟨x, y⟩ := z
  exact (block_graph_member TP TM x y).symm

end Hilbert

run_cmd recordBoundary "CROSSED_GRAPH_HOMEOMORPHISM"

theorem original_dense_closed_chiral_adjoint_pair_has_same_self_adjoint_block :
  ∀ (SP SM : Type u)
      [NormedAddCommGroup SP] [InnerProductSpace ℂ SP] [CompleteSpace SP]
      [NormedAddCommGroup SM] [InnerProductSpace ℂ SM] [CompleteSpace SM],
    ∀ (TP : SP →ₗ.[ℂ] SM) (TM : SM →ₗ.[ℂ] SP),
      Dense (TP.domain : Set SP) → Dense (TM.domain : Set SM) →
      IsClosed (TP.graph : Set (SP × SM)) → IsClosed (TM.graph : Set (SM × SP)) →
      TP.adjoint = TM → TM.adjoint = TP →
      let H := WithLp 2 (SP × SM);
      ∃ D : H →ₗ.[ℂ] H,
        (∀ x : H, x ∈ D.domain ↔ (WithLp.ofLp x).1 ∈ TP.domain ∧ (WithLp.ofLp x).2 ∈ TM.domain) ∧
        (∀ x y : H, (x, y) ∈ D.graph ↔
          ((WithLp.ofLp x).1, (WithLp.ofLp y).2) ∈ TP.graph ∧
          ((WithLp.ofLp x).2, (WithLp.ofLp y).1) ∈ TM.graph) ∧
        Dense (D.domain : Set H) ∧ IsClosed (D.graph : Set (H × H)) ∧ D.adjoint = D ∧
        (∀ (coreP : Set (SP × SM)) (coreM : Set (SM × SP)),
          closure coreP = (TP.graph : Set (SP × SM)) → closure coreM = (TM.graph : Set (SM × SP)) →
          closure { z : H × H |
            ((WithLp.ofLp z.1).1, (WithLp.ofLp z.2).2) ∈ coreP ∧
            ((WithLp.ofLp z.1).2, (WithLp.ofLp z.2).1) ∈ coreM } = (D.graph : Set (H × H))) := by
  intro SP SM _ _ _ _ _ _ TP TM hDenseP hDenseM hClosedP hClosedM hAdjP hAdjM
  dsimp only
  let D := blockOperator TP TM
  have hDense : Dense (D.domain : Set (Direct SP SM)) := block_domain_dense hDenseP hDenseM
  have hClosed : IsClosed (D.graph : Set (Direct SP SM × Direct SP SM)) := by
    change IsClosed ((blockOperator TP TM).graph : Set (Direct SP SM × Direct SP SM))
    rw [← block_graph_preimage TP TM]
    exact (hClosedP.prod hClosedM).preimage splitGraphs.continuous
  have hAdjGraphP : TP.graph.adjoint = TM.graph := by
    rw [← TP.adjoint_graph_eq_graph_adjoint hDenseP, hAdjP]
  have hAdjGraphM : TM.graph.adjoint = TP.graph := by
    rw [← TM.adjoint_graph_eq_graph_adjoint hDenseM, hAdjM]
  have hSelf : D.adjoint = D := by
    apply LinearPMap.eq_of_eq_graph
    exact (D.adjoint_graph_eq_graph_adjoint hDense).trans (block_adjoint_graph hAdjGraphP hAdjGraphM)
  refine ⟨D, blockDomain_mem TP TM, block_graph_member TP TM, hDense, hClosed, hSelf, ?_⟩
  intro coreP coreM hCoreP hCoreM
  change closure (splitGraphs ⁻¹' (coreP ×ˢ coreM)) =
    ((blockOperator TP TM).graph : Set (Direct SP SM × Direct SP SM))
  rw [← splitGraphs.preimage_closure, closure_prod_eq, hCoreP, hCoreM,
    block_graph_preimage TP TM]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OffDiagonalBlockOfSameActualChiralAdjoints
