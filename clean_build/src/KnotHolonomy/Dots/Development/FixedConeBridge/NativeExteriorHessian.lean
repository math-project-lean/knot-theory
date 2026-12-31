import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorForwardWeak
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorReverseWeak
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorGraphAssembly

/-! Actual exterior minimal admission for the unchanged original native
Hessian. Both coordinate weak bridges, the actual compact approximants,
density transport, and original compact graph closure are now supplied.
Only genuine vanishing of the input near the omitted knot is required. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff SchwartzMap Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open SphereIntegration GaugeGeometry ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection

/-- Every actual original maximal input vanishing a.e. on a genuine positive
tube belongs to the unchanged original minimal domain. No analytic supplier,
output support, auxiliary-domain, or local-regularity hypothesis is added. -/
theorem nativeExterior_maximal_mem_minimal (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u g : H K nu)
    (hu : ∀ᵐ p ∂patchedConeMeasure K nu, p ∈ complementTubeBall K R → u p = 0)
    (hg : (u,g) ∈ (maximalHessian K hnu z₀ A hA hreg).graph) :
    u ∈ (minimalHessian K hnu z₀ A hA hreg).domain := by
  exact nativeExterior_original_domain_of_real_weak_bridge K hnu z₀ hR hRt A hA hreg u hu
    (nativeExteriorOperatorPlateau K z₀ hR hRt)
    (nativeExteriorOperatorPlateau_hasCompactSupport K z₀ hR hRt)
    (nativeExteriorTransposePrincipal K hnu.ne' z₀
      (nativeExteriorOuterRadius_pos K z₀ hR hRt) (nativeExteriorOuterRadius_le_tube K z₀ hR hRt))
    (nativeExteriorTransposeZeroth K hnu.ne' z₀
      (nativeExteriorOuterRadius_pos K z₀ hR hRt) (nativeExteriorOuterRadius_le_tube K z₀ hR hRt)
      A hA hreg)
    (nativeExteriorWeightedForwardL2 K hnu.ne' z₀
      (nativeExteriorOuterRadius_pos K z₀ hR hRt) (nativeExteriorOuterRadius_le_tube K z₀ hR hRt)
      (nativeExteriorPlateauL2 K nu z₀ hR hRt g))
    (nativeExterior_maximal_real_weak_pairing K hnu z₀ hR hRt A hA hreg u g hu hg)
    (nativeExteriorOperatorPlateau_weightedForward_fixed K hnu.ne' z₀ hR hRt u)
    (fun f hf => nativeExteriorNested_compact_return_mem_maximal K hnu z₀ hR hRt A hA hreg f hf)

/-- The entire original exterior maximal pair, including its actual old
output, lies in the original minimal graph. Output equality follows from the
genuine maximal partial-map uniqueness, with no support premise on that output. -/
theorem nativeExterior_maximal_graph_mem_minimal (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u g : H K nu)
    (hu : ∀ᵐ p ∂patchedConeMeasure K nu, p ∈ complementTubeBall K R → u p = 0)
    (hg : (u,g) ∈ (maximalHessian K hnu z₀ A hA hreg).graph) :
    (u,g) ∈ (minimalHessian K hnu z₀ A hA hreg).graph := by
  let T := minimalHessian K hnu z₀ A hA hreg
  let S := maximalHessian K hnu z₀ A hA hreg
  have huT : u ∈ T.domain := nativeExterior_maximal_mem_minimal K hnu z₀ hR hRt A hA hreg u g hu hg
  have hp := T.mem_graph ⟨u,huT⟩
  have hpm := LinearPMap.le_graph_of_le (minimalHessian_le_maximal K hnu z₀ A hA hreg) hp
  have he := S.mem_graph_snd_inj hpm hg rfl
  exact (congrArg (fun y : H K nu => (u,y) ∈ T.graph) he).mp hp

end KnotHolonomy.Dots.Development.FixedConeBridge
