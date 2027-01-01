import KnotHolonomy.ContractRevision20261029.NativeClosedHessianKernelProjection

/-! A closed real Hilbert graph is recovered by its adjoint pairings.
Thus symmetry of the actual maximal graph, once supplied by global
physical Green, implies equality with the original minimal closed graph.
The maximal symmetry premise is explicit here and is not claimed proved.
This repairs the FAILED CP071 draft by using the existing double-orthogonal
closure identity directly, so no missing projection instance is postulated.
SOURCE ONLY until a matching kernel-on verification receipt is available. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261030.ActualClosedGraphMaximalSymmetry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem actualClosedGraph_mem_of_adjoint_pairings
    (G : Submodule ℝ (E × E)) (hG : IsClosed (G : Set (E × E))) (p : E × E)
    (hp : ∀ a b, (a,b) ∈ G.adjoint → inner ℝ b p.1 = inner ℝ a p.2) : p ∈ G := by
  let L : ClosedSubmodule ℝ (WithLp 2 (E × E)) :=
    ⟨G.comap (WithLp.linearEquiv 2 ℝ (E × E)).toLinearMap,
      hG.preimage (WithLp.prod_continuous_ofLp 2 E E)⟩
  let x := WithLp.toLp 2 p
  have horth (v : WithLp 2 (E × E)) (hv : v ∈ L.toSubmoduleᗮ) : inner ℝ v x = 0 := by
    let a := (WithLp.ofLp v).1
    let b := (WithLp.ofLp v).2
    have hab : (b,-a) ∈ G.adjoint := by
      rw [Submodule.mem_adjoint_iff]
      intro c d hcd
      have hcdL : WithLp.toLp 2 (c,d) ∈ L.toSubmodule := hcd
      have hh := L.toSubmodule.inner_right_of_mem_orthogonal hcdL hv
      simp only [WithLp.prod_inner_apply] at hh
      change inner ℝ d b-inner ℝ c (-a)=0
      rw [inner_neg_right]
      change inner ℝ c a+inner ℝ d b=0 at hh
      linarith
    have hh := hp b (-a) hab
    rw [inner_neg_left] at hh
    change inner ℝ a p.1+inner ℝ b p.2=0
    linarith
  have hxorth : x ∈ L.toSubmoduleᗮᗮ := by
    exact horth
  rw [Submodule.orthogonal_orthogonal_eq_closure,
    L.isClosed.submodule_topologicalClosure_eq] at hxorth
  exact hxorth

theorem actualClosedOperator_selfAdjoint_of_maximal_pairing
    (T : E →ₗ.[ℝ] E) (hdense : Dense (T.domain : Set E)) (hclosed : T.IsClosed)
    (hsym : T.IsFormalAdjoint T)
    (hmax : ∀ u w v y : E, (u,w) ∈ T†.graph → (v,y) ∈ T†.graph →
      inner ℝ w v = inner ℝ u y) : IsSelfAdjoint T := by
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply le_antisymm
  · apply LinearPMap.le_graph_iff.mp
    intro p hp
    apply actualClosedGraph_mem_of_adjoint_pairings T.graph hclosed p
    intro a b hab
    have hab' : (a,b) ∈ T†.graph := by
      rw [LinearPMap.adjoint_graph_eq_graph_adjoint hdense]
      exact hab
    have hh := hmax p.1 p.2 a b hp hab'
    calc
      inner ℝ b p.1 = inner ℝ p.1 b := real_inner_comm _ _
      _ = inner ℝ p.2 a := hh.symm
      _ = inner ℝ a p.2 := real_inner_comm _ _
  · exact hsym.le_adjoint hdense

#print axioms actualClosedGraph_mem_of_adjoint_pairings
#print axioms actualClosedOperator_selfAdjoint_of_maximal_pairing
end KnotHolonomy.ContractRevision20261030.ActualClosedGraphMaximalSymmetry
end
