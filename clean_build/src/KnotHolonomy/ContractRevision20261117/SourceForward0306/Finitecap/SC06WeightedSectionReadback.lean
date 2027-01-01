import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06WeightedLocalPullback
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
open SC01
variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N] [FiniteDimensional ℝ E']
variable (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
variable [IsManifold I ∞ M] [IsManifold J ∞ N]
variable (S : TopologicalSpace.Opens N) (f : N → M) (hf : ContMDiffOn J I ∞ f S)
variable (w : N → ℝ) (hw : ContMDiff J 𝓘(ℝ,ℝ) ∞ w)
variable (hzero : ∀ y ∉ S, ∀ᶠ v in 𝓝 y, w v = 0)
variable (i : M → N) (hi : ContMDiff I J ∞ i) (hin : ∀ b, i b ∈ S)
variable (hret : ∀ b, f (i b) = b) (hone : ∀ b, w (i b) = 1)
include hin hret hone in
theorem weightedSection_identity (k : ℕ) :
    (nativeSmoothPullback J I hi k).comp (weightedNative I J S f hf w hw hzero k) = LinearMap.id := by
  ext a : 1
  apply Subtype.ext
  funext b
  have hd := ((hf (i b) (hin b)).contMDiffAt (S.isOpen.mem_nhds (hin b))).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp b hd ((hi b).mdifferentiableAt (by simp))
  have heq : f ∘ i = id := funext hret
  have h : rawPullback J I i k (weightedRaw I J f w k a.val) b =
      w (i b) • rawPullback I I (f ∘ i) k a.val b := by
    ext v
    change w (i b) • a.val (f (i b)) (fun j => mfderiv J I f (i b) (mfderiv I J i b (v j))) =
      w (i b) • a.val (f (i b)) (fun j => mfderiv I I (f ∘ i) b (v j))
    rw [hcomp]; rfl
  rw [heq,rawPullback_id,hone] at h
  change rawPullback J I i k (weightedRaw I J f w k a.val) b = a.val b
  exact h.trans (by ext v; exact one_smul ℝ (a.val b v))
#print axioms weightedSection_identity
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
