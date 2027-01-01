import AD011013AffineClosureV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function CategoryTheory Manifold Convexity
open scoped Topology ContDiff Manifold Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD01Reentry1013
#check StdSimplex.isEmbedding_toFun_comp_weights
#check StdSimplex.weights_iConvexComb
/-- The literal affine reparametrization is a continuous map of closed simplices. -/
theorem affineSimplex_continuous {a b : ℕ} (v : Fin a → StdSimplex ℝ (Fin b)) :
    Continuous (affineSimplex v) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin b)).continuous_iff.mpr
  change Continuous (fun w : StdSimplex ℝ (Fin a) => fun j => (affineSimplex v w).weights j)
  have h : Continuous (fun w : StdSimplex ℝ (Fin a) => fun i => w.weights i) :=
    continuous_pi (fun i => StdSimplex.continuous_weights_apply ℝ i)
  simpa only [Function.comp_def,affineWeights_onSimplex] using (affineWeights v).continuous.comp h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD01Reentry1013
