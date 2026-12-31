import KnotHolonomy.Dots.Development.FixedConeBridge.HilbertPartialGraph

/-!
# Small perturbations of actual closed partial graphs

This theorem is about the original partial-map domains and outputs.  Its
starting self-duality and its output-difference estimate are explicit inputs;
the native analytic suppliers are applied in a separate consumer.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped InnerProductSpace

namespace KnotHolonomy.Dots.Development.FixedConeBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The genuine quarter-turn in the ordinary Hilbert product. -/
def hilbertGraphRotation : WithLp 2 (H × H) →ₗᵢ[ℝ] WithLp 2 (H × H) where
  toFun w := WithLp.toLp 2 (-w.snd,w.fst)
  map_add' u v := by
    apply (WithLp.linearEquiv 2 ℝ (H × H)).injective
    exact Prod.ext (neg_add u.snd v.snd) rfl
  map_smul' c u := by
    apply (WithLp.linearEquiv 2 ℝ (H × H)).injective
    exact Prod.ext (smul_neg c u.snd).symm rfl
  norm_map' w := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
    change ‖-w.snd‖ ^ 2 + ‖w.fst‖ ^ 2 = ‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2
    rw [norm_neg,add_comm]

theorem hilbertGraphRotation_twice (w : WithLp 2 (H × H)) :
    hilbertGraphRotation (hilbertGraphRotation w) = -w := rfl

/-- Vanishing symplectic pairing is exactly the ordinary operator graph test. -/
theorem hilbertGraphRotation_inner_zero_iff (u v : WithLp 2 (H × H)) :
    ⟪hilbertGraphRotation u,v⟫_ℝ = 0 ↔
      ⟪v.snd,u.fst⟫_ℝ = ⟪v.fst,u.snd⟫_ℝ := by
  change ⟪-u.snd,v.fst⟫_ℝ + ⟪u.fst,v.snd⟫_ℝ = 0 ↔ _
  rw [inner_neg_left]
  have h1 := real_inner_comm u.snd v.fst
  have h2 := real_inner_comm u.fst v.snd
  constructor <;> intro h <;> linarith

/-- Ordinary formal adjointness on any two literal graph pairs. -/
theorem formalAdjoint_graph_pair (T S : H →ₗ.[ℝ] H) (h : T.IsFormalAdjoint S)
    (r s : H × H) (hr : r ∈ T.graph) (hs : s ∈ S.graph) :
    ⟪r.2,s.1⟫_ℝ = ⟪r.1,s.2⟫_ℝ := by
  obtain ⟨u,hu⟩ := (LinearPMap.mem_graph_iff' T).mp hr
  obtain ⟨v,hv⟩ := (LinearPMap.mem_graph_iff' S).mp hs
  rw [← hu,← hv]
  exact h u v

/-- A full-domain weak test applies to every literal graph pair. -/
theorem weak_pairing_of_partial_graph (T : H →ₗ.[ℝ] H) (x y : H)
    (hw : ∀ u : T.domain, ⟪y,u.val⟫_ℝ = ⟪x,T u⟫_ℝ)
    (r : H × H) (hr : r ∈ T.graph) :
    ⟪y,r.1⟫_ℝ = ⟪x,r.2⟫_ℝ := by
  obtain ⟨u,hu⟩ := (LinearPMap.mem_graph_iff' T).mp hr
  rw [← hu]
  exact hw u

variable [CompleteSpace H]

/-- A genuinely small output perturbation on the original common first
domain preserves graph self-duality.  The baseline is used explicitly. -/
theorem partial_graph_selfdual_of_small_output_difference
    (T : H →ₗ.[ℝ] H) (hT : T.IsClosed) (hTsym : T.IsFormalAdjoint T)
    (S : H →ₗ.[ℝ] H) (hS : S.IsClosed) (hSsym : S.IsFormalAdjoint S)
    (hd : T.domain ≤ S.domain)
    (hbase : ∀ x y : H,
      (∀ u : T.domain, ⟪y,u.val⟫_ℝ = ⟪x,T u⟫_ℝ) → (x,y) ∈ T.graph)
    (k : ℝ) (hk : 0 ≤ k) (hk1 : k < 1)
    (hb : ∀ u : T.domain,
      ‖S ⟨u.val,hd u.property⟩ - T u‖ ≤ k * max ‖u.val‖ ‖T u‖)
    (x y : H) (hw : ∀ u : S.domain, ⟪y,u.val⟫_ℝ = ⟪x,S u⟫_ℝ) :
    (x,y) ∈ S.graph := by
  let G := hilbertPartialGraph T hT
  let : CompleteSpace G.toSubmodule := by
    change CompleteSpace G
    infer_instance
  let F := hilbertPartialGraphMap T hT S hS hd
  have hG : ∀ w : WithLp 2 (H × H),
      (∀ g : G, ⟪hilbertGraphRotation g.val,w⟫_ℝ = 0) ↔ w ∈ G := by
    intro w
    constructor
    · intro hwG
      apply (mem_hilbertPartialGraph T hT w).mpr
      apply hbase w.fst w.snd
      intro u
      let g : G := ⟨WithLp.toLp 2 (u.val,T u),
        (mem_hilbertPartialGraph T hT _).mpr (T.mem_graph u)⟩
      exact (hilbertGraphRotation_inner_zero_iff g.val w).mp (hwG g)
    · intro hwG g
      apply (hilbertGraphRotation_inner_zero_iff g.val w).mpr
      exact formalAdjoint_graph_pair T T hTsym (WithLp.ofLp w) (WithLp.ofLp g.val)
        ((mem_hilbertPartialGraph T hT w).mp hwG)
        ((mem_hilbertPartialGraph T hT g.val).mp g.property)
  have hFsym : ∀ g h : G, ⟪hilbertGraphRotation (F g),F h⟫_ℝ = 0 := by
    intro g h
    apply (hilbertGraphRotation_inner_zero_iff (F g) (F h)).mpr
    exact formalAdjoint_graph_pair S S hSsym (WithLp.ofLp (F h)) (WithLp.ofLp (F g))
      (hilbertPartialGraphMap_mem T hT S hS hd h)
      (hilbertPartialGraphMap_mem T hT S hS hd g)
  have hsmall : ‖F - G.toSubmodule.subtypeL‖ < 1 :=
    (hilbertPartialGraphMap_sub_norm_le T hT S hS hd k hk hb).trans_lt hk1
  have hwF : ∀ g : G, ⟪hilbertGraphRotation (F g),WithLp.toLp 2 (x,y)⟫_ℝ = 0 := by
    intro g
    apply (hilbertGraphRotation_inner_zero_iff (F g) (WithLp.toLp 2 (x,y))).mpr
    exact weak_pairing_of_partial_graph S x y hw (WithLp.ofLp (F g))
      (hilbertPartialGraphMap_mem T hT S hS hd g)
  obtain ⟨g,hg⟩ := small_symplectic_range_maximal hilbertGraphRotation
    hilbertGraphRotation_twice G.toSubmodule hG F hFsym hsmall
    (WithLp.toLp 2 (x,y)) hwF
  have hm := hilbertPartialGraphMap_mem T hT S hS hd g
  change WithLp.ofLp (F g) ∈ S.graph at hm
  exact Eq.mp (congrArg (fun w : WithLp 2 (H × H) => WithLp.ofLp w ∈ S.graph) hg) hm

end KnotHolonomy.Dots.Development.FixedConeBridge
