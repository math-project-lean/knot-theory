import P040SmoothOrientationCoordinates

/-! The same original smooth top form supplies an actual continuous
orientation of the tangent bundle, hence a TauCeti manifold orientation. -/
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

lemma topFormChartDensity_eventually_same_sign (a : M) :
    ∀ᶠ p in 𝓝 a,
      0 < topFormChartDensity O a (extChartAt (𝓡 n) a p) *
        topFormChartDensity O a (extChartAt (𝓡 n) a a) := by
  have hc := (topFormChartDensity_continuousOn O a).continuousAt
    ((chartAt (Model n) a).open_source.mem_nhds (mem_chart_source _ _))
  have hn := topFormChartDensity_ne_zero O a a (mem_chart_source _ _)
  exact (hc.mul_const _).eventually (Ioi_mem_nhds (mul_self_pos.mpr hn))

def topFormVectorBundleOrientation :
    TauCeti.VectorBundleOrientation (Model n) (TangentSpace (𝓡 n) : M → Type _) (Fin n) where
  toFun := topFormOrientationAt O
  eventually_mapOrientation_eq' := by
    intro a
    filter_upwards [topFormChartDensity_eventually_same_sign O a] with p hp
    intro hbase
    have hp' : p ∈ (chartAt (Model n) a).source := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hbase
    have ha : a ∈ (chartAt (Model n) a).source := mem_chart_source _ _
    rw [map_topFormOrientationAt O a p hp',map_topFormOrientationAt O a a ha]
    apply (ray_eq_iff _ _).mpr
    rw [(topFormChartCoordinate O a p hp').eq_smul_basis_det
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis,
      (topFormChartCoordinate O a a ha).eq_smul_basis_det
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
    apply sameRay_smul_smul_of_mul_nonneg
    change 0 ≤ topFormChartCoordinate O a p hp' (EuclideanSpace.basisFun (Fin n) ℝ) *
      topFormChartCoordinate O a a ha (EuclideanSpace.basisFun (Fin n) ℝ)
    rw [topFormChartCoordinate_basis,topFormChartCoordinate_basis]
    exact hp.le

def topFormManifoldOrientation : TauCeti.Manifold.Orientation (𝓡 n) M (Fin n) :=
  TauCeti.Manifold.Orientation.ofVectorBundleOrientation
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation (by simp [Model])
    (topFormVectorBundleOrientation O)

lemma topFormManifoldOrientation_at (p : M) :
    (topFormManifoldOrientation O).toVectorBundleOrientation p = topFormOrientationAt O p := by
  exact congrArg (fun o : TauCeti.VectorBundleOrientation (Model n)
    (TangentSpace (𝓡 n) : M → Type _) (Fin n) => o p)
      (TauCeti.Manifold.Orientation.toVectorBundleOrientation_ofVectorBundleOrientation _ _ _)

#print axioms topFormVectorBundleOrientation
#print axioms topFormManifoldOrientation
#print axioms topFormManifoldOrientation_at
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Orientation
