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
variable {E₀ H₀ P₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
  [TopologicalSpace P₀] [ChartedSpace H₀ P₀] [FiniteDimensional ℝ E₀]
variable (L : ModelWithCorners ℝ E₀ H₀) [IsManifold L ∞ P₀]
variable (i : P₀ → N) (hi : ContMDiff L J ∞ i) (hin : ∀ b, i b ∈ S)
variable (g : P₀ → M) (hg : ContMDiff L I ∞ g)
variable (hret : ∀ b, f (i b) = g b) (hone : ∀ b, w (i b) = 1)
include hin hret hone in
theorem weightedNative_agrees_on_one (k : ℕ) :
    (nativeSmoothPullback J L hi k).comp (weightedNative I J S f hf w hw hzero k) = nativeSmoothPullback I L hg k := by
  ext a : 1
  apply Subtype.ext
  funext b
  have hd := ((hf (i b) (hin b)).contMDiffAt (S.isOpen.mem_nhds (hin b))).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp b hd ((hi b).mdifferentiableAt (by simp))
  have heq : f ∘ i = g := funext hret
  have h : rawPullback J L i k (weightedRaw I J f w k a.val) b =
      w (i b) • rawPullback I L (f ∘ i) k a.val b := by
    ext v
    change w (i b) • a.val (f (i b)) (fun j => mfderiv J I f (i b) (mfderiv L J i b (v j))) =
      w (i b) • a.val (f (i b)) (fun j => mfderiv L I (f ∘ i) b (v j))
    rw [hcomp]; rfl
  rw [heq,hone] at h
  change rawPullback J L i k (weightedRaw I J f w k a.val) b = rawPullback I L g k a.val b
  exact h.trans (by ext v; exact one_smul ℝ (rawPullback I L g k a.val b v))
#print axioms weightedNative_agrees_on_one
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
