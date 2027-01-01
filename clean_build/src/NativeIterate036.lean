import LiftSector036
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativePullback
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Function Manifold Topology
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Knot036Recovered
open SC01

section Composition
variable {E H M E' H' N E'' H'' P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  [TopologicalSpace P] [ChartedSpace H'' P] [FiniteDimensional ℝ E'']
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  (K : ModelWithCorners ℝ E'' H'')
  [IsManifold I ∞ M] [IsManifold J ∞ N] [IsManifold K ∞ P]
  {f : N → M} {g : P → N}

theorem comp (hf : ContMDiff J I ∞ f) (hg : ContMDiff K J ∞ g) (k : ℕ) :
    (nativeSmoothPullback J K hg k).comp (nativeSmoothPullback I J hf k) =
      nativeSmoothPullback I K (hf.comp hg) k := by
  ext a : 1
  apply Subtype.ext
  funext p
  ext v
  change a.val (f (g p)) ((mfderiv J I f (g p)) ∘ ((mfderiv K J g p) ∘ v)) =
    a.val ((f ∘ g) p) ((mfderiv K I (f ∘ g) p) ∘ v)
  rw [mfderiv_comp p (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))]
  rfl
end Composition

section Iteration
variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

theorem identity (k : ℕ) :
    nativeSmoothPullback (M := M) (N := M) I I contMDiff_id k = LinearMap.id := by
  ext a : 1
  apply Subtype.ext
  funext p
  change (a.val p).compContinuousLinearMap (mfderiv I I id p) = a.val p
  rw [mfderiv_id]
  ext v
  rfl

theorem iterate {f : M → M} (hf : ContMDiff I I ∞ f) (k m : ℕ) :
    (nativeSmoothPullback I I hf k) ^ m =
      nativeSmoothPullback I I (hf.iterate m) k := by
  induction m with
  | zero =>
    change (LinearMap.id : NativeSmooth (M := M) I k →ₗ[ℂ] _) =
      nativeSmoothPullback I I contMDiff_id k
    exact (identity (M := M) I k).symm
  | succ m ih =>
    rw [pow_succ, ih]
    change (nativeSmoothPullback I I (hf.iterate m) k).comp
      (nativeSmoothPullback I I hf k) = _
    rw [comp]
    simp only [Function.iterate_succ']

theorem period {f : M → M} (hf : ContMDiff I I ∞ f) (n : ℕ)
    (period : f^[n] = id) (k : ℕ) :
    (nativeSmoothPullback I I hf k) ^ n = 1 := by
  rw [iterate]
  simp only [period]
  exact identity I k

end Iteration

#print axioms comp
#print axioms identity
#print axioms iterate
#print axioms period
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Knot036Recovered
