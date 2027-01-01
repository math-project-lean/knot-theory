import KnotHolonomy.ContractRevision20261020.NativeConeHessianClosedOperator

/-!
The adjoint domain of the SAME actual native closed Hessian is characterized
by testing the SAME original compact smooth Hessian.  There is no abstract
replacement operator and no local regularity assumption in this equality.
The geometric full-cover weak equation must now be derived from these
literal core tests; self-adjointness still requires its actual solution to
belong to the original graph closure.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

/-- The exact original compact core is in the SAME closed operator graph. -/
theorem nativeCompactCoreGraphMap_mem_closedGraph
    (u : nativeCompactSmoothCore K nu z₀) :
    (nativeCompactCoreValueMap K hnu z₀ u,
      nativeCompactCoreHessianMap K hnu z₀ A hA hreg u) ∈
        (nativeClosedConeHessian K hnu z₀ A hA hreg).graph := by
  change (nativeCompactCoreValueMap K hnu z₀ u,
      nativeCompactCoreHessianMap K hnu z₀ A hA hreg u) ∈
    ((nativeClosedConeHessian K hnu z₀ A hA hreg).graph : Set (H K nu × H K nu))
  rw [nativeClosedConeHessian_graph_coe]
  apply subset_closure
  rw [← nativeCompactCoreGraphMap_range]
  exact ⟨u, rfl⟩

/-- Maximal weak graph equality for the actual cone Hilbert space and
the original compact smooth core.  These are literal pairings with the
native geometric Hessian, not a new first-order model. -/
theorem nativeClosedConeHessian_adjoint_graph_iff_core
    (x y : H K nu) :
    (x,y) ∈ (nativeClosedConeHessian K hnu z₀ A hA hreg)†.graph ↔
      ∀ u : nativeCompactSmoothCore K nu z₀,
        inner ℝ x (nativeCompactCoreHessianMap K hnu z₀ A hA hreg u) =
          inner ℝ y (nativeCompactCoreValueMap K hnu z₀ u) := by
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint
    (nativeClosedConeHessian_dense_domain K hnu z₀ A hA hreg), Submodule.mem_adjoint_iff]
  constructor
  · intro h u
    have hu := h _ _ (nativeCompactCoreGraphMap_mem_closedGraph K hnu z₀ A hA hreg u)
    have he := sub_eq_zero.mp hu
    change inner ℝ (nativeCompactCoreHessianMap K hnu z₀ A hA hreg u) x =
      inner ℝ (nativeCompactCoreValueMap K hnu z₀ u) y at he
    calc
      _ = inner ℝ (nativeCompactCoreHessianMap K hnu z₀ A hA hreg u) x := real_inner_comm _ _
      _ = inner ℝ (nativeCompactCoreValueMap K hnu z₀ u) y := he
      _ = _ := real_inner_comm _ _
  · intro h a b hab
    let C : Set (H K nu × H K nu) :=
      {p | inner ℝ p.2 x = inner ℝ p.1 y}
    have hC : IsClosed C := isClosed_eq (continuous_snd.inner continuous_const)
      (continuous_fst.inner continuous_const)
    have hcore : compactHessianGraph K hnu z₀ A hA hreg ⊆ C := by
      rw [← nativeCompactCoreGraphMap_range]
      rintro p ⟨u, rfl⟩
      change inner ℝ (nativeCompactCoreHessianMap K hnu z₀ A hA hreg u) x =
        inner ℝ (nativeCompactCoreValueMap K hnu z₀ u) y
      calc
        _ = inner ℝ x (nativeCompactCoreHessianMap K hnu z₀ A hA hreg u) := real_inner_comm _ _
        _ = inner ℝ y (nativeCompactCoreValueMap K hnu z₀ u) := h u
        _ = _ := real_inner_comm _ _
    have hclosed : closedCompactHessianGraph K hnu z₀ A hA hreg ⊆ C :=
      closure_minimal hcore hC
    have hp : (a,b) ∈ closedCompactHessianGraph K hnu z₀ A hA hreg := by
      rw [← nativeClosedConeHessian_graph_coe]
      exact hab
    exact sub_eq_zero.mpr (hclosed hp)

/-- The SAME adjoint-domain element has precisely a native L2 source
representing its original core-test functional. -/
theorem nativeClosedConeHessian_adjoint_domain_iff_core
    (x : H K nu) :
    x ∈ (nativeClosedConeHessian K hnu z₀ A hA hreg)†.domain ↔
      ∃ y : H K nu, ∀ u : nativeCompactSmoothCore K nu z₀,
        inner ℝ x (nativeCompactCoreHessianMap K hnu z₀ A hA hreg u) =
          inner ℝ y (nativeCompactCoreValueMap K hnu z₀ u) := by
  constructor
  · intro hx
    refine ⟨(nativeClosedConeHessian K hnu z₀ A hA hreg)† ⟨x,hx⟩, ?_⟩
    exact (nativeClosedConeHessian_adjoint_graph_iff_core K hnu z₀ A hA hreg _ _).mp
      ((nativeClosedConeHessian K hnu z₀ A hA hreg)†.mem_graph ⟨x,hx⟩)
  · rintro ⟨y,hy⟩
    have hgraph := (nativeClosedConeHessian_adjoint_graph_iff_core K hnu z₀ A hA hreg x y).mpr hy
    obtain ⟨z,hz,_⟩ := (LinearPMap.mem_graph_iff _).mp hgraph
    change (z : H K nu) = x at hz
    rw [← hz]
    exact z.property

end KnotHolonomy.ContractRevision20261020.NativeFredholm
