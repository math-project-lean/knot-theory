import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeExteriorCompactness
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeExteriorFirstRegularity

/-!
# Actual exterior compactness of the unchanged native graph inclusion

The actual local native core equations supply bounded H¹ realizations and
Rellich compactness at every point of the fixed exterior.  Genuine inverse
coordinate returns, the bounded target indicator, and a constructed finite
subcover assemble compactness of the original exterior graph-value map.
No analytic local-regularity or compactness certificate is assumed here.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace SchwartzMap Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development
open SingularAnalysis SingularAnalysis.FixedCone FixedConeBridge
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections
open SU2HilbertTrace SU2OneForm SpatialHessian
open KnotHolonomy.Analysis.SU2AngularConnection

/-- The actual native graph's exterior value is compact for every genuine
positive core radius and every actual smooth connection. -/
theorem nativeExteriorGraphValue_isCompact
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p w, A p w ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) :
    IsCompactOperator ((nativeExteriorForwardL2 K hnu.ne' z₀ hR hRt).comp
      (nativeGraphValue K hnu z₀ A hA hreg)) := by
  classical
  have hlocal (x : nativeExteriorSpatialSet K z₀ R) :=
    nativeExterior_local_compact_exists K hnu z₀ hR hRt A hA hreg
      (nativeExteriorPointOfSpatial K z₀ R x)
      (nativeExteriorPointOfSpatial_outside K z₀ R x)
  choose eta heta using hlocal
  apply nativeExteriorForward_compact_of_local_outer K hnu.ne' z₀
    (nativeExteriorOuterRadius_pos K z₀ hR hRt) hR
    (nativeExteriorOuterRadius_le K z₀ hR hRt) hRt
    (nativeGraphValue K hnu z₀ A hA hreg)
    (fun x => nativeFrozenSpatialChange K hnu.ne' z₀ (nativeExteriorPointOfSpatial K z₀ R x)) eta
  · intro x
    simpa only [Filter.EventuallyEq, nativeExteriorPointOfSpatial_frozenCenter] using (heta x).2.1
  · intro x
    simpa only [nativeExteriorLocalizedValue, ContinuousLinearMap.comp_assoc] using (heta x).2.2

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
