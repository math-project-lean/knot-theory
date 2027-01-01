import KnotHolonomy.ContractRevision20261109.SourceOpenMetricEquality

/-! Smoothness of the actual metric pullback to an open submanifold,
with the underlying metric field kept explicit. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Manifold Filter Topology Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceOpenMetricSmooth
open SourceOpenMetricEquality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

theorem open_metric_quadratic_smooth
    (A : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (V : Set M)
    (hA : ContMDiffOn I.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle I M => A z.proj z.2 z.2) {z | z.proj ∈ V})
    (U : TopologicalSpace.Opens M) (hU : ∀ y : U, y.val ∈ V) :
    ContMDiff I.tangent 𝓘(ℝ,ℝ) ∞ (openMetricQuadratic I U A) := by
  have hT : ContMDiff I.tangent I.tangent ∞ (tangentMap I I (Subtype.val : U → M)) :=
    (contMDiff_subtype_val (I := I) (U := U) (n := ∞)).contMDiff_tangentMap
      (m := ∞) (by simp)
  exact hA.comp_contMDiff hT (fun z => hU z.proj)

#print axioms open_metric_quadratic_smooth
end KnotHolonomy.ContractRevision20261109.SourceOpenMetricSmooth
