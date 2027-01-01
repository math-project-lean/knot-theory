import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07PullbackComposition
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
open Function Manifold
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
open SC01
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
local notation "IP" => I.prod 𝓘(ℝ,ℝ)

theorem nativePullback_pointwise_congr {f g : M → M} (hf : ContMDiff I I ∞ f)
    (hg : ContMDiff I I ∞ g) (he : ∀ p, f p = g p) (k : ℕ) :
    nativeSmoothPullback I I hf k = nativeSmoothPullback I I hg k := by
  have h : f = g := funext he
  subst g
  rfl

theorem nativePullback_id (k : ℕ) :
    nativeSmoothPullback I I (show ContMDiff I I ∞ (id : M → M) from contMDiff_id) k = LinearMap.id := by
  ext a : 1
  apply Subtype.ext
  exact rawPullback_id I k a.val

theorem smoothTimeSlice (t : ℝ) : ContMDiff I IP ∞ (fun p : M => (p,t)) :=
  contMDiff_id.prodMk contMDiff_const

theorem nativeHomotopy_slice {f : M × ℝ → M} (hf : ContMDiff IP I ∞ f)
    (t : ℝ) (k : ℕ) {u : M → M} (hu : ContMDiff I I ∞ u)
    (he : ∀ p, f (p,t) = u p) :
    (nativeSmoothPullback IP I (smoothTimeSlice I t) k).comp
      (nativeSmoothPullback I IP hf k) = nativeSmoothPullback I I hu k := by
  rw [nativePullback_comp I IP I hf (smoothTimeSlice I t) k]
  exact nativePullback_pointwise_congr I _ hu he k

#print axioms nativePullback_id
#print axioms nativeHomotopy_slice
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
