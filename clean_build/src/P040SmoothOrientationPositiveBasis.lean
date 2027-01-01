import P040SmoothOrientationBridge
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
open Set Function Filter Bundle Manifold Module
open scoped Topology ContDiff Manifold
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Orientation
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (𝓡 n) ∞ M] (O : SmoothOrientation (n:=n) M)

lemma topFormManifoldOrientation_positive_basis (p : M)
    (L : Model n ≃L[ℝ] TangentSpace (𝓡 n) p)
    (positive : 0 < O.topForm p (fun i => L (EuclideanSpace.basisFun (Fin n) ℝ i))) :
    Orientation.map (Fin n) L.toLinearEquiv
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation =
        (topFormManifoldOrientation O).toVectorBundleOrientation p := by
  rw [topFormManifoldOrientation_at,←Module.Basis.orientation_map]
  apply (ray_eq_iff _ _).mpr
  rw [(O.topForm p).toAlternatingMap.eq_smul_basis_det
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map L.toLinearEquiv)]
  exact SameRay.sameRay_pos_smul_right _ positive

lemma topFormManifoldOrientation_positive_coordinates (p : M)
    (L : Model n ≃L[ℝ] TangentSpace (𝓡 n) p)
    (positive : 0 < O.topForm p (fun i => L (EuclideanSpace.basisFun (Fin n) ℝ i))) :
    Orientation.map (Fin n) L.symm.toLinearEquiv
      ((topFormManifoldOrientation O).toVectorBundleOrientation p) =
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation := by
  rw [←topFormManifoldOrientation_positive_basis O p L positive]
  exact (Orientation.map (Fin n) L.toLinearEquiv).symm_apply_apply _

#print axioms topFormManifoldOrientation_positive_basis
#print axioms topFormManifoldOrientation_positive_coordinates
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Orientation
