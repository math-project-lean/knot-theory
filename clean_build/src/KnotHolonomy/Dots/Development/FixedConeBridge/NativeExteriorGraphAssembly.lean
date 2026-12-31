import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorWeightedCompactGraph
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorNestedL2
import KnotHolonomy.Dots.Development.FixedConeBridge.RealVariableNormalizedApproximation

/-! Structural assembly of the already proved real compact graph approximation
with genuine weighted native compact graph admission and closure. The two
native weak bridge obligations remain explicit below and must be discharged
by the separate actual-coordinate integration proof. This module alone does
not assert a new unconditional native exterior regularity theorem. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff SchwartzMap Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection

/-- Exact original minimal-domain admission once the genuine forward weak
equation and reverse compact weak-pair bridge have been supplied. The kernel,
scale sequence, compact smooth approximants, density bounds, and closed-limit
argument are all derived, and every approximant uses the actual outer return. -/
theorem nativeExterior_original_domain_of_real_weak_bridge (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u : H K nu)
    (hu : ∀ᵐ p ∂patchedConeMeasure K nu, p ∈ complementTubeBall K R → u p = 0)
    (chi : 𝓢(Spatial,ℝ)) (hchi : HasCompactSupport (chi : Spatial → ℝ))
    (a : Fin 3 → 𝓢(Spatial,RealForm →L[ℝ] RealForm))
    (b : 𝓢(Spatial,RealForm →L[ℝ] RealForm)) (G : RealSpatialL2)
    (hw : RealVariableWeakPairing a b (nativeExteriorWeightedForwardL2 K hnu.ne' z₀ hR hRt u) G)
    (hfix : ∀ᵐ x : Spatial ∂volume,
      chi x • (nativeExteriorWeightedForwardL2 K hnu.ne' z₀ hR hRt u) x =
        (nativeExteriorWeightedForwardL2 K hnu.ne' z₀ hR hRt u) x)
    (hreturn : ∀ f : 𝓢(Spatial,RealForm), tsupport f ⊆ tsupport chi →
      (nativeExteriorWeightedReturnL2 K hnu.ne' z₀
        (nativeExteriorOuterRadius_pos K z₀ hR hRt) (nativeExteriorOuterRadius_le_tube K z₀ hR hRt)
        (f.toLp 2 volume),
       nativeExteriorWeightedReturnL2 K hnu.ne' z₀
        (nativeExteriorOuterRadius_pos K z₀ hR hRt) (nativeExteriorOuterRadius_le_tube K z₀ hR hRt)
        (realVariableSchwartzOutput a b f)) ∈ (maximalHessian K hnu z₀ A hA hreg).graph) :
    u ∈ (minimalHessian K hnu z₀ A hA hreg).domain := by
  obtain ⟨f,_hc,hs,hlim⟩ := exists_real_variable_compact_graph_sequence_of_real_cutoff
    chi hchi a b (nativeExteriorWeightedForwardL2 K hnu.ne' z₀ hR hRt u) G hw hfix
  have h := nativeExteriorWeightedGraphLimit_mem_minimal K hnu z₀
    (nativeExteriorOuterRadius_pos K z₀ hR hRt) (nativeExteriorOuterRadius_le_tube K z₀ hR hRt)
    A hA hreg f (fun n => realVariableSchwartzOutput a b (f n))
    (nativeExteriorWeightedForwardL2 K hnu.ne' z₀ hR hRt u) G
    (fun n => hreturn (f n) (hs n)) hlim
  rw [nativeExteriorWeightedReturnL2_forward_outer K hnu.ne' z₀ hR hRt u hu] at h
  exact LinearPMap.mem_domain_of_mem_graph h

end KnotHolonomy.Dots.Development.FixedConeBridge
