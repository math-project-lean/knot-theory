import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeCoreLinear
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeClosability
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! Actual minimal closed native Hessian, built from the genuine compact core.
Its graph is proved exactly equal to the previously constructed closure. No
self-adjoint or maximal-domain identification is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

/-- The graph submodule consists of precisely the same actual compact B pairs. -/
theorem compactHessianGraphSubmodule_coe :
    (compactHessianGraphSubmodule K z₀ hnu A hA hreg : Set (H K nu × H K nu)) =
      compactHessianGraph K hnu z₀ A hA hreg := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.val, u.property, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩

/-- The closed graph submodule is the literal previously proved closed relation. -/
theorem compactHessianGraphSubmodule_closure_coe :
    ((compactHessianGraphSubmodule K z₀ hnu A hA hreg).topologicalClosure : Set (H K nu × H K nu)) =
      closedCompactHessianGraph K hnu z₀ A hA hreg := by
  rw [Submodule.topologicalClosure_coe, compactHessianGraphSubmodule_coe]
  rfl

theorem compactHessianGraphSubmodule_zero_input (x : H K nu × H K nu)
    (hx : x ∈ compactHessianGraphSubmodule K z₀ hnu A hA hreg) (h0 : x.1 = 0) : x.2 = 0 := by
  have he : x ∈ compactHessianGraph K hnu z₀ A hA hreg := by
    rwa [← compactHessianGraphSubmodule_coe]
  have hc : x ∈ closedCompactHessianGraph K hnu z₀ A hA hreg := subset_closure he
  have hp : x = (0, x.2) := Prod.ext h0 rfl
  rw [hp] at hc
  exact closedCompactHessianGraph_zero_input K hnu z₀ A hA hreg hc

/-- The original compact native operator is a genuine partial real-linear map in H. -/
def compactHessianOperator : H K nu →ₗ.[ℝ] H K nu :=
  (compactHessianGraphSubmodule K z₀ hnu A hA hreg).toLinearPMap

theorem compactHessianOperator_graph :
    (compactHessianOperator K hnu z₀ A hA hreg).graph = compactHessianGraphSubmodule K z₀ hnu A hA hreg :=
  Submodule.toLinearPMap_graph_eq _ (compactHessianGraphSubmodule_zero_input K hnu z₀ A hA hreg)

/-- Genuine closability of the original native compact operator. -/
theorem compactHessianOperator_isClosable : (compactHessianOperator K hnu z₀ A hA hreg).IsClosable := by
  refine ⟨(compactHessianGraphSubmodule K z₀ hnu A hA hreg).topologicalClosure.toLinearPMap, ?_⟩
  rw [compactHessianOperator_graph]
  symm
  apply Submodule.toLinearPMap_graph_eq
  intro x hx h0
  have he : x ∈ closedCompactHessianGraph K hnu z₀ A hA hreg := by
    rwa [← compactHessianGraphSubmodule_closure_coe]
  have hp : x = (0, x.2) := Prod.ext h0 rfl
  rw [hp] at he
  exact closedCompactHessianGraph_zero_input K hnu z₀ A hA hreg he

/-- The actual minimal closed realization, namely the closure of the genuine compact native B. -/
def minimalHessian : H K nu →ₗ.[ℝ] H K nu := (compactHessianOperator K hnu z₀ A hA hreg).closure

theorem minimalHessian_graph_submodule :
    (minimalHessian K hnu z₀ A hA hreg).graph =
      (compactHessianGraphSubmodule K z₀ hnu A hA hreg).topologicalClosure := by
  rw [minimalHessian, ← (compactHessianOperator_isClosable K hnu z₀ A hA hreg).graph_closure_eq_closure_graph,
    compactHessianOperator_graph]

/-- Exact actual graph equality; no new abstract realization is substituted. -/
theorem minimalHessian_graph :
    ((minimalHessian K hnu z₀ A hA hreg).graph : Set (H K nu × H K nu)) =
      closedCompactHessianGraph K hnu z₀ A hA hreg := by
  rw [minimalHessian_graph_submodule, compactHessianGraphSubmodule_closure_coe]

theorem minimalHessian_isClosed : (minimalHessian K hnu z₀ A hA hreg).IsClosed :=
  (compactHessianOperator_isClosable K hnu z₀ A hA hreg).closure_isClosed

/-- Ordinary symmetry of this actual minimal realization; equality with its adjoint is not inferred. -/
theorem minimalHessian_isFormalAdjoint :
    (minimalHessian K hnu z₀ A hA hreg).IsFormalAdjoint (minimalHessian K hnu z₀ A hA hreg) := by
  have aux (T : H K nu →ₗ.[ℝ] H K nu)
      (hT : ∀ r s : H K nu × H K nu, r ∈ T.graph → s ∈ T.graph →
        ⟪r.2, s.1⟫_ℝ = ⟪r.1, s.2⟫_ℝ) : T.IsFormalAdjoint T := by
    intro u v
    exact hT (u.val, T u) (v.val, T v) (T.mem_graph u) (T.mem_graph v)
  apply aux (minimalHessian K hnu z₀ A hA hreg)
  intro r s hr hs
  have he := minimalHessian_graph K hnu z₀ A hA hreg
  change r ∈ ((minimalHessian K hnu z₀ A hA hreg).graph : Set (H K nu × H K nu)) at hr
  change s ∈ ((minimalHessian K hnu z₀ A hA hreg).graph : Set (H K nu × H K nu)) at hs
  rw [he] at hr hs
  exact closedCompactHessianGraph_green K hnu z₀ A hA hreg (r := r) (s := s) hr hs

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
