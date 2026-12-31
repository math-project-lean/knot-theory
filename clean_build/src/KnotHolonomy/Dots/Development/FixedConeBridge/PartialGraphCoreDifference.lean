import KnotHolonomy.Dots.Development.FixedConeBridge.HilbertPartialGraph

/-!
# Extending an actual core output estimate to the original closed domain

The second operator is closed and defined on the original first domain.
Its genuine graph map is continuous by the closed graph theorem.  Orthogonal
projection is used only to extend a continuous test function to the ambient
product, so the already proved sharp core estimate passes to its closure.
Neither operator, domain, output, nor the constant in that estimate changes.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped InnerProductSpace

namespace KnotHolonomy.Dots.Development.FixedConeBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

/-- The sharp output-difference bound on a genuine graph core holds on the
unchanged closed partial-map domain. -/
theorem partial_graph_output_difference_of_core
    {D : Type*} (i t s : D → H)
    (T : H →ₗ.[ℝ] H) (hT : T.IsClosed)
    (S : H →ₗ.[ℝ] H) (hS : S.IsClosed) (hd : T.domain ≤ S.domain)
    (hcore : (T.graph : Set (H × H)) =
      closure (Set.range (fun d : D => (i d,t d))))
    (hscore : ∀ d : D, (i d,s d) ∈ S.graph)
    (k : ℝ) (hb : ∀ d : D, ‖s d - t d‖ ≤ k * max ‖i d‖ ‖t d‖)
    (u : T.domain) :
    ‖S ⟨u.val,hd u.property⟩ - T u‖ ≤ k * max ‖u.val‖ ‖T u‖ := by
  let G := hilbertPartialGraph T hT
  let F := hilbertPartialGraphMap T hT S hS hd
  let P : (H × H) →L[ℝ] G := G.toSubmodule.orthogonalProjectionOnto.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap
  let L := (F - G.toSubmodule.subtypeL).comp P
  have hnorm (p : H × H) (hp : p ∈ T.graph) :
      ‖L p‖ = ‖S ⟨p.1,hd (LinearPMap.mem_domain_of_mem_graph hp)⟩ - p.2‖ := by
    let g : G := ⟨WithLp.toLp 2 p,(mem_hilbertPartialGraph T hT _).mpr hp⟩
    have hP : P p = g := by
      change G.toSubmodule.orthogonalProjectionOnto g.val = g
      exact G.toSubmodule.orthogonalProjectionOnto_mem_subspace_eq_self g
    change ‖F (P p) - (P p).val‖ = _
    rw [hP,hilbertPartialGraphMap_sub_norm,← hilbertPartialGraph_output T hT g]
    rfl
  have hc : IsClosed {p : H × H | ‖L p‖ ≤ k * ‖p‖} :=
    isClosed_le L.continuous.norm (continuous_const.mul continuous_norm)
  have htcore (d : D) : (i d,t d) ∈ T.graph := by
    change (i d,t d) ∈ (T.graph : Set (H × H))
    rw [hcore]
    exact subset_closure ⟨d,rfl⟩
  have hall : (T.graph : Set (H × H)) ⊆ {p : H × H | ‖L p‖ ≤ k * ‖p‖} := by
    rw [hcore]
    apply closure_minimal _ hc
    rintro _ ⟨d,rfl⟩
    change ‖L (i d,t d)‖ ≤ k * ‖(i d,t d)‖
    rw [hnorm _ (htcore d),Prod.norm_def]
    have he := (LinearPMap.image_iff
      (hd (LinearPMap.mem_domain_of_mem_graph (htcore d)))).mpr (hscore d)
    rw [← he]
    exact hb d
  have h := hall (T.mem_graph u)
  change ‖L (u.val,T u)‖ ≤ k * ‖(u.val,T u)‖ at h
  rw [hnorm _ (T.mem_graph u),Prod.norm_def] at h
  exact h

end KnotHolonomy.Dots.Development.FixedConeBridge
