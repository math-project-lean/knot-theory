import KnotHolonomy.ContractRevision20261020.NativeConeHessianCoreDensity
import KnotHolonomy.ContractRevision20261020.NativeConeHessianGraphSymmetry

/-! Single-valuedness of the SAME literal closed native Hessian graph follows
from its proved symmetry and its proved dense original domain. This does not
identify it with its adjoint or impose a new boundary domain. -/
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

theorem nativeSymmetricRelation_singleValued {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : Set (V × V))
    (hR : ∀ p ∈ R, ∀ q ∈ R, inner ℝ p.2 q.1 = inner ℝ p.1 q.2)
    (hd : Dense (Prod.fst '' R)) {x y z : V}
    (hy : (x,y) ∈ R) (hz : (x,z) ∈ R) : y = z := by
  have ho : ∀ v ∈ Prod.fst '' R, inner ℝ (y-z) v = 0 := by
    rintro v ⟨p,hp,rfl⟩
    rw [inner_sub_left,hR (x,y) hy p hp,hR (x,z) hz p hp,sub_self]
  have hc : IsClosed {v : V | inner ℝ (y-z) v = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hzero : inner ℝ (y-z) (y-z) = 0 := closure_minimal ho hc (hd (y-z))
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

theorem nativeClosedCompactHessianGraph_singleValued {x y z : H K nu}
    (hy : (x,y) ∈ closedCompactHessianGraph K hnu z₀ A hA hreg)
    (hz : (x,z) ∈ closedCompactHessianGraph K hnu z₀ A hA hreg) : y = z :=
  nativeSymmetricRelation_singleValued _
    (nativeClosedCompactHessianGraph_symmetric K hnu z₀ A hA hreg)
    (nativeClosedCompactHessianGraph_first_dense K hnu z₀ A hA hreg) hy hz

end KnotHolonomy.ContractRevision20261020.NativeFredholm
