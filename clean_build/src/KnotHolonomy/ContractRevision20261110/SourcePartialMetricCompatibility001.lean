import KnotHolonomy.ContractRevision20261110.SourcePartialMetricPullback001

/-!
Equality of inverse-derivative metric transports.  Every tangent map below
is a literal mfderiv.  The first lemma removes the harmless off-target
anchor used to totalize an actual open inclusion.  The second compares two
actual piece tensors through a common smooth overlap, with all derivative
slots retained.  The SOURCE callers supply the overlap from the fixed
two-cap quotient; this helper supplies no geometric hypothesis.

DRAFT_UNBUILT: kernel build and exact-owner recursive audit are pending.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourcePartialMetricCompatibility001
open SourcePartialMetricPullback001

universe u v w z
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {N : Type u} {P : Type v} {M : Type w} {C : Type z}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]

/-- The inverse values of two totalizations of the same open inclusion
coincide on their common target.  No inhabitedness of the piece is assumed
apart from the actual partial maps already being used. -/
theorem partialInverse_eq_of_same_map
    (e f : PartialDiffeomorph I I N M ∞)
    (he : ∀ q : N, q ∈ e.source) (hf : ∀ q : N, q ∈ f.source)
    (hmap : ∀ q : N, e q = f q)
    (p : M) (hp : p ∈ e.target) (hp' : p ∈ f.target) :
    e.symm p = f.symm p := by
  apply f.injOn (hf _) (hf _)
  exact (hmap (e.symm p)).symm.trans
    ((e.right_inv hp).trans (f.right_inv hp').symm)

theorem partialInverse_eventuallyEq_of_same_map
    (e f : PartialDiffeomorph I I N M ∞)
    (he : ∀ q : N, q ∈ e.source) (hf : ∀ q : N, q ∈ f.source)
    (hmap : ∀ q : N, e q = f q)
    (p : M) (hp : p ∈ e.target) (hp' : p ∈ f.target) :
    (e.symm : M → N) =ᶠ[𝓝 p] (f.symm : M → N) := by
  filter_upwards [e.open_target.mem_nhds hp,f.open_target.mem_nhds hp'] with q hq hq'
  exact partialInverse_eq_of_same_map I e f he hf hmap q hq hq'

/-- The metric readback is independent of the off-target anchor, including
both actual derivatives of the inverse. -/
theorem partialInverseMetric_eq_of_same_map
    (e f : PartialDiffeomorph I I N M ∞)
    (he : ∀ q : N, q ∈ e.source) (hf : ∀ q : N, q ∈ f.source)
    (hmap : ∀ q : N, e q = f q)
    (g : ∀ q : N, TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (p : M) (hp : p ∈ e.target) (hp' : p ∈ f.target) :
    partialInverseMetric I e g p = partialInverseMetric I f g p := by
  change (N → (E →L[ℝ] E →L[ℝ] ℝ)) at g
  have hv := partialInverse_eq_of_same_map I e f he hf hmap p hp hp'
  have hd : mfderiv I I e.symm p = mfderiv I I f.symm p :=
    (partialInverse_eventuallyEq_of_same_map I e f he hf hmap p hp hp').mfderiv_eq
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  change g (e.symm p) (mfderiv I I e.symm p a) (mfderiv I I e.symm p b) =
    g (f.symm p) (mfderiv I I f.symm p a) (mfderiv I I f.symm p b)
  rw [hv,hd]

/-- Pulling an inverse-transported metric back through an actual common
overlap cancels precisely the derivative of that inclusion. -/
theorem partialInverseMetric_common_readback
    (e : PartialDiffeomorph I I N M ∞)
    (g : ∀ q : N, TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (f : C → N) (hf : ContMDiff I I ∞ f) (hsource : ∀ q : C, f q ∈ e.source)
    (q : C) (a b : TangentSpace I q) :
    partialInverseMetric I e g (e (f q))
      (mfderiv I I ((e : N → M) ∘ f) q a)
      (mfderiv I I ((e : N → M) ∘ f) q b) =
        g (f q) (mfderiv I I f q a) (mfderiv I I f q b) := by
  have he := (e.contMDiffOn_toFun (f q) (hsource q)).contMDiffAt
    (e.open_source.mem_nhds (hsource q))
  rw [mfderiv_comp q (he.mdifferentiableAt (by simp))
    ((hf q).mdifferentiableAt (by simp))]
  exact partialInverseMetric_actual_readback I e g (f q) (hsource q) _ _

/-- Equality on a genuine common overlap gives equality of the two tensors
on the SAME ambient tangent fibre.  Surjectivity is required of the actual
common inclusion derivative, and is supplied by the actual open inclusions
in the two-cap caller. -/
theorem partialInverseMetric_eq_of_common_pullback
    (e : PartialDiffeomorph I I N M ∞)
    (e' : PartialDiffeomorph I I P M ∞)
    (g : ∀ q : N, TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (g' : ∀ q : P, TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (f : C → N) (f' : C → P)
    (hf : ContMDiff I I ∞ f) (hf' : ContMDiff I I ∞ f')
    (hsource : ∀ q : C, f q ∈ e.source)
    (hsource' : ∀ q : C, f' q ∈ e'.source)
    (hpoint : ∀ q : C, e (f q) = e' (f' q))
    (hmetric : ∀ q : C, ∀ a b : TangentSpace I q,
      g (f q) (mfderiv I I f q a) (mfderiv I I f q b) =
        g' (f' q) (mfderiv I I f' q a) (mfderiv I I f' q b))
    (q : C)
    (honto : Surjective (mfderiv I I ((e : N → M) ∘ f) q)) :
    partialInverseMetric I e g (e (f q)) =
      partialInverseMetric I e' g' (e (f q)) := by
  have hfun : (e : N → M) ∘ f = (e' : P → M) ∘ f' := funext hpoint
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  obtain ⟨a',rfl⟩ := honto a
  obtain ⟨b',rfl⟩ := honto b
  calc
    _ = g (f q) (mfderiv I I f q a') (mfderiv I I f q b') :=
      partialInverseMetric_common_readback I e g f hf hsource q a' b'
    _ = g' (f' q) (mfderiv I I f' q a') (mfderiv I I f' q b') := hmetric q a' b'
    _ = partialInverseMetric I e' g' (e (f q))
        (mfderiv I I ((e : N → M) ∘ f) q a')
        (mfderiv I I ((e : N → M) ∘ f) q b') := by
      rw [hpoint q,hfun]
      exact (partialInverseMetric_common_readback I e' g' f' hf' hsource' q a' b').symm

#print axioms partialInverseMetric_eq_of_same_map
#print axioms partialInverseMetric_common_readback
#print axioms partialInverseMetric_eq_of_common_pullback
end KnotHolonomy.ContractRevision20261110.SourcePartialMetricCompatibility001
