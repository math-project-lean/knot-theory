import P037GlobalMetricTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1000000
open Set Function Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037GlobalMetric
open P037OriginalFlat P037MetricGluing

universe u v w
variable {M : Type u} [TopologicalSpace M]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {n : ℕ} [NeZero n]
  (f : M ≃ₜ M) (hf : ContMDiff I I ∞ f) (period : ∀ p, f^[n] p=p)
  (g : M → E →L[ℝ] E →L[ℝ] ℝ)
  (hg : ∀ (p : M) (v w : E), g (f p) (mfderiv I I f p v) (mfderiv I I f p w)=g p v w)

include hg in
theorem nativeFinite_metric (k : ZMod n) (p : M) (v w : E) :
    g (nativeFiniteDiffeomorph I f hf period k p)
      (mfderiv I I (nativeFiniteDiffeomorph I f hf period k) p v)
      (mfderiv I I (nativeFiniteDiffeomorph I f hf period k) p w) = g p v w := by
  have he : (nativeFiniteDiffeomorph I f hf period k : M → M) = f^[k.val] := by
    funext q
    exact nativeIterateHomeomorph_apply f k.val q
  rw [he]
  exact metric_iterate I f hf g hg k.val p v w

variable {m : ℕ} {ι : Type u}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)

include hg in
theorem nativeFinite_chartTensor (k : ZMod n) (i j : ι) (z : NativeE m)
    (hz : z ∈ (globalDeckChange I C (nativeFiniteDiffeomorph I f hf period) k i j).source)
    (v w : NativeE m) :
    chartTensor I g (C j) (globalDeckChange I C (nativeFiniteDiffeomorph I f hf period) k i j z)
      (fderiv ℝ (globalDeckChange I C (nativeFiniteDiffeomorph I f hf period) k i j) z v)
      (fderiv ℝ (globalDeckChange I C (nativeFiniteDiffeomorph I f hf period) k i j) z w) =
      chartTensor I g (C i) z v w :=
  chartTensor_cross I I (nativeFiniteDiffeomorph I f hf period k).toPartialDiffeomorph
    (C i) (C j) g g (fun p _ => nativeFinite_metric I f hf period g hg k p) z hz v w

#print axioms nativeFinite_metric
#print axioms nativeFinite_chartTensor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037GlobalMetric
