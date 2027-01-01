import KnotHolonomy.ContractRevision20261020.NativeConeHessianLinearGraph
import KnotHolonomy.ContractRevision20261020.NativeConeHessianClosability
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! The SAME literal native fixed-cone compact-core graph closure defines
a densely defined closed symmetric operator in the original H. Its graph
is proved equal to the original closure. No self-adjoint domain equality,+compact resolvent, or spectral gap is built into the construction. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace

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

theorem nativeClosedHessianGraphSubmodule_vertical_zero
    (p : H K nu × H K nu)
    (hp : p ∈ nativeClosedHessianGraphSubmodule K hnu z₀ A hA hreg)
    (hz : p.1 = 0) : p.2 = 0 := by
  rcases p with ⟨x,y⟩
  change x = 0 at hz
  subst x
  have hy : (0,y) ∈ closedCompactHessianGraph K hnu z₀ A hA hreg := by
    rw [← nativeClosedHessianGraphSubmodule_coe K hnu z₀ A hA hreg]
    exact hp
  have hzero : (0,0) ∈ closedCompactHessianGraph K hnu z₀ A hA hreg := by
    rw [← nativeClosedHessianGraphSubmodule_coe K hnu z₀ A hA hreg]
    exact (nativeClosedHessianGraphSubmodule K hnu z₀ A hA hreg).zero_mem
  exact nativeClosedCompactHessianGraph_singleValued K hnu z₀ A hA hreg hy hzero

def nativeClosedConeHessian : H K nu →ₗ.[ℝ] H K nu :=
  (nativeClosedHessianGraphSubmodule K hnu z₀ A hA hreg).toLinearPMap

theorem nativeClosedConeHessian_graph :
    (nativeClosedConeHessian K hnu z₀ A hA hreg).graph =
      nativeClosedHessianGraphSubmodule K hnu z₀ A hA hreg :=
  Submodule.toLinearPMap_graph_eq _
    (nativeClosedHessianGraphSubmodule_vertical_zero K hnu z₀ A hA hreg)

theorem nativeClosedConeHessian_graph_coe :
    ((nativeClosedConeHessian K hnu z₀ A hA hreg).graph : Set (H K nu × H K nu)) =
      closedCompactHessianGraph K hnu z₀ A hA hreg := by
  rw [nativeClosedConeHessian_graph,nativeClosedHessianGraphSubmodule_coe]

theorem nativeClosedConeHessian_domain :
    ((nativeClosedConeHessian K hnu z₀ A hA hreg).domain : Set (H K nu)) =
      Prod.fst '' closedCompactHessianGraph K hnu z₀ A hA hreg := by
  change Prod.fst '' (nativeClosedHessianGraphSubmodule K hnu z₀ A hA hreg : Set (H K nu × H K nu)) = _
  rw [nativeClosedHessianGraphSubmodule_coe]

theorem nativeClosedConeHessian_dense_domain :
    Dense ((nativeClosedConeHessian K hnu z₀ A hA hreg).domain : Set (H K nu)) := by
  rw [nativeClosedConeHessian_domain]
  exact nativeClosedCompactHessianGraph_first_dense K hnu z₀ A hA hreg

theorem nativeClosedConeHessian_isClosed :
    (nativeClosedConeHessian K hnu z₀ A hA hreg).IsClosed := by
  change IsClosed ((nativeClosedConeHessian K hnu z₀ A hA hreg).graph : Set (H K nu × H K nu))
  rw [nativeClosedConeHessian_graph_coe]
  exact isClosed_closure

theorem nativeClosedConeHessian_symmetric :
    (nativeClosedConeHessian K hnu z₀ A hA hreg).IsFormalAdjoint
      (nativeClosedConeHessian K hnu z₀ A hA hreg) := by
  intro x y
  let T := nativeClosedConeHessian K hnu z₀ A hA hreg
  have hx : (x.val,T x) ∈ closedCompactHessianGraph K hnu z₀ A hA hreg := by
    rw [← nativeClosedConeHessian_graph_coe K hnu z₀ A hA hreg]
    exact T.mem_graph x
  have hy : (y.val,T y) ∈ closedCompactHessianGraph K hnu z₀ A hA hreg := by
    rw [← nativeClosedConeHessian_graph_coe K hnu z₀ A hA hreg]
    exact T.mem_graph y
  exact nativeClosedCompactHessianGraph_symmetric K hnu z₀ A hA hreg _ hx _ hy

end KnotHolonomy.ContractRevision20261020.NativeFredholm
