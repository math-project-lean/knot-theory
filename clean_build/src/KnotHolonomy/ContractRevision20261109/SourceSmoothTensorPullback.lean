import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! Literal bilinear tensor pullback and its smooth quadratic evaluation.
These lemmas retain the actual tangent derivative and corner models. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceSmoothTensorPullback
variable {E H M E' H' N E'' H'' P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  [TopologicalSpace P] [ChartedSpace H'' P]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  (K : ModelWithCorners ℝ E'' H'')

def smoothTensorPullback (f : M → N)
    (g : ∀ y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ)
    (z : M) : TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ :=
  let D := mfderiv I J f z
  (D.precomp ℝ).comp ((g (f z)).comp D)

theorem smoothTensorPullback_apply (f : M → N)
    (g : ∀ y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ)
    (z : M) (u v : TangentSpace I z) :
    smoothTensorPullback I J f g z u v = g (f z) (mfderiv I J f z u) (mfderiv I J f z v) := rfl

theorem smoothTensorPullback_symmetric (f : M → N)
    (g : ∀ y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ)
    (hg : ∀ y u v, g y u v = g y v u) (z : M) (u v : TangentSpace I z) :
    smoothTensorPullback I J f g z u v = smoothTensorPullback I J f g z v u := hg _ _ _

theorem smoothTensorPullback_nonneg (f : M → N)
    (g : ∀ y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ)
    (hg : ∀ y u, 0 ≤ g y u u) (z : M) (u : TangentSpace I z) :
    0 ≤ smoothTensorPullback I J f g z u u := hg _ _

theorem smoothTensorPullback_comp (f : M → N) (q : N → P)
    (g : ∀ y : P, TangentSpace K y →L[ℝ] TangentSpace K y →L[ℝ] ℝ)
    (hf : MDifferentiable I J f) (hq : MDifferentiable J K q) :
    smoothTensorPullback I J f (smoothTensorPullback J K q g)=
      smoothTensorPullback I K (q ∘ f) g := by
  funext z
  ext u v
  simp only [smoothTensorPullback_apply,mfderiv_comp z (hq _) (hf _)]
  rfl

theorem smoothTensorPullback_id
    (g : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) :
    smoothTensorPullback I I id g=g := by
  funext z
  ext u v
  simp only [smoothTensorPullback_apply,mfderiv_id,ContinuousLinearMap.id_apply,id_eq]

theorem smoothTensorPullback_quadratic_smooth [IsManifold I ∞ M] [IsManifold J ∞ N]
    (f : M → N) (hf : ContMDiff I J ∞ f)
    (g : ∀ y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ)
    (hg : ContMDiff J.tangent 𝓘(ℝ,ℝ) ∞
      (fun y : TangentBundle J N => g y.proj y.2 y.2)) :
    ContMDiff I.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle I M => smoothTensorPullback I J f g z.proj z.2 z.2) := by
  exact hg.comp (hf.contMDiff_tangentMap (m := ∞) (by simp))

#print axioms smoothTensorPullback_comp
#print axioms smoothTensorPullback_quadratic_smooth
end KnotHolonomy.ContractRevision20261109.SourceSmoothTensorPullback
