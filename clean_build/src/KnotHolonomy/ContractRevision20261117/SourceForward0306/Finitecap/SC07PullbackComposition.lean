import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativePullback
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
open SC01
variable {E H M E' H' N E'' H'' P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  [TopologicalSpace P] [ChartedSpace H'' P]
variable (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  (L : ModelWithCorners ℝ E'' H'')
variable {f : N → M} {g : P → N}
variable (hf : MDifferentiable J I f) (hg : MDifferentiable L J g)

include hf hg in
theorem rawPullback_comp (k : ℕ) :
    (rawPullback J L g k).comp (rawPullback I J f k) = rawPullback I L (f ∘ g) k := by
  ext a : 1
  funext p
  change ((a (f (g p))).compContinuousLinearMap (mfderiv J I f (g p))).compContinuousLinearMap
      (mfderiv L J g p) = (a (f (g p))).compContinuousLinearMap (mfderiv L I (f ∘ g) p)
  rw [mfderiv_comp p (hf (g p)) (hg p)]
  rfl

variable [IsManifold I ∞ M] [IsManifold J ∞ N] [IsManifold L ∞ P]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E'']
variable (hfs : ContMDiff J I ∞ f) (hgs : ContMDiff L J ∞ g)

theorem nativePullback_comp (k : ℕ) :
    (nativeSmoothPullback J L hgs k).comp (nativeSmoothPullback I J hfs k) =
      nativeSmoothPullback I L (hfs.comp hgs) k := by
  ext a : 1
  apply Subtype.ext
  exact LinearMap.congr_fun
    (rawPullback_comp I J L (hfs.mdifferentiable (by simp)) (hgs.mdifferentiable (by simp)) k) a.val

#print axioms nativePullback_comp
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
