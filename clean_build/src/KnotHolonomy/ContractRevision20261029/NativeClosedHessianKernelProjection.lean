import KnotHolonomy.ContractRevision20261020.NativeConeHessianClosedOperator
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Orthogonal projection onto the kernel of the SAME original closed
minimal native Hessian. Closedness follows from its already proved graph
closedness. No self-adjointness or finite-dimensionality is required. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff InnerProductSpace LinearPMap Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261029.NativeClosedHessianKernelProjection
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020.NativeFredholm

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

theorem nativeClosedHessian_mem_kernel_iff (x : H K nu) :
    x ∈ (nativeClosedConeHessian K hnu z0 A hA hreg).ker ↔
      (x,0) ∈ (nativeClosedConeHessian K hnu z0 A hA hreg).graph := by
  rw [LinearPMap.mem_ker_iff,LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨y,hxy,hy⟩
    exact ⟨y,hxy.symm,hy⟩
  · rintro ⟨y,hyx,hy⟩
    exact ⟨y,hyx.symm,hy⟩

theorem nativeClosedHessian_kernel_isClosed :
    IsClosed ((nativeClosedConeHessian K hnu z0 A hA hreg).ker : Set (H K nu)) := by
  let T := nativeClosedConeHessian K hnu z0 A hA hreg
  have he : (T.ker : Set (H K nu)) = (fun x : H K nu => (x,(0 : H K nu))) ⁻¹'
      (T.graph : Set (H K nu × H K nu)) := by
    ext x
    exact nativeClosedHessian_mem_kernel_iff K hnu z0 A hA hreg x
  rw [he]
  exact (nativeClosedConeHessian_isClosed K hnu z0 A hA hreg).preimage
    (continuous_id.prodMk continuous_const)

def nativeClosedHessianKernelSubspace : ClosedSubmodule ℝ (H K nu) :=
  ⟨(nativeClosedConeHessian K hnu z0 A hA hreg).ker,
    nativeClosedHessian_kernel_isClosed K hnu z0 A hA hreg⟩

/-- Projection onto the literal original minimal/closed kernel. -/
def nativeClosedHessianKernelProjection : H K nu →L[ℝ] H K nu :=
  (nativeClosedHessianKernelSubspace K hnu z0 A hA hreg).toSubmodule.starProjection

theorem nativeClosedHessianKernelProjection_mem (x : H K nu) :
    (nativeClosedHessianKernelProjection K hnu z0 A hA hreg x,0) ∈
      (nativeClosedConeHessian K hnu z0 A hA hreg).graph := by
  apply (nativeClosedHessian_mem_kernel_iff K hnu z0 A hA hreg _).mp
  exact Submodule.starProjection_apply_mem
    (nativeClosedHessianKernelSubspace K hnu z0 A hA hreg).toSubmodule x

theorem nativeClosedHessianKernelProjection_norm_le (x : H K nu) :
    ‖nativeClosedHessianKernelProjection K hnu z0 A hA hreg x‖ ≤ ‖x‖ :=
  Submodule.norm_starProjection_apply_le
    (nativeClosedHessianKernelSubspace K hnu z0 A hA hreg).toSubmodule x

/-- The original kernel pairings determine the whole original kernel
projection, without finite dimension or a self-adjoint extension. -/
theorem nativeClosedHessianKernelProjection_eq_of_pairings
    (x y : H K nu)
    (h : ∀ xi : H K nu,
      (xi,0) ∈ (nativeClosedConeHessian K hnu z0 A hA hreg).graph →
      inner ℝ x xi = inner ℝ y xi) :
    nativeClosedHessianKernelProjection K hnu z0 A hA hreg x =
      nativeClosedHessianKernelProjection K hnu z0 A hA hreg y := by
  let N := nativeClosedHessianKernelSubspace K hnu z0 A hA hreg
  have ho : x-y ∈ N.toSubmoduleᗮ := by
    apply (N.toSubmodule.mem_orthogonal' (x-y)).mpr
    intro xi hxi
    have hk := (nativeClosedHessian_mem_kernel_iff K hnu z0 A hA hreg xi).mp hxi
    rw [inner_sub_left,h xi hk,sub_self]
  have hz : N.toSubmodule.orthogonalProjectionOnto (x-y) = 0 :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr ho
  have hz' : N.toSubmodule.starProjection (x-y) = 0 := congrArg Subtype.val hz
  change N.toSubmodule.starProjection x = N.toSubmodule.starProjection y
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact hz'

#print axioms nativeClosedHessian_kernel_isClosed
#print axioms nativeClosedHessianKernelProjection_mem
#print axioms nativeClosedHessianKernelProjection_norm_le
#print axioms nativeClosedHessianKernelProjection_eq_of_pairings
end KnotHolonomy.ContractRevision20261029.NativeClosedHessianKernelProjection
end
