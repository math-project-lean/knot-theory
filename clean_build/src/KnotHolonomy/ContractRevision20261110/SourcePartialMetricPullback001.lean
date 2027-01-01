import KnotHolonomy.ContractRevision20261109.SourceSmoothTensorPullback
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Metric transport by the actual inverse of a partial diffeomorphism.
These elementary local statements are used for the three genuine piece
inclusions. Their hypotheses are local tensor properties, and this module
does not supply any original SOURCE hypothesis or a global operator. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261110.SourcePartialMetricPullback001
open KnotHolonomy.ContractRevision20261109.SourceSmoothTensorPullback

universe u v
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {N : Type u} {M : Type v}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (e : PartialDiffeomorph I I N M ∞)
  (g : ∀ p : N, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)

def partialInverseMetric (p : M) :
    TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
  smoothTensorPullback I I e.symm g p

theorem partialInverseMetric_apply (p : M) (u v : TangentSpace I p) :
    partialInverseMetric I e g p u v =
      g (e.symm p) (mfderiv I I e.symm p u)
        (mfderiv I I e.symm p v) := rfl

theorem partialInverseMetric_symmetric
    (hs : ∀ p : N, ∀ u v : TangentSpace I p, g p u v = g p v u)
    (p : M) (u v : TangentSpace I p) :
    partialInverseMetric I e g p u v = partialInverseMetric I e g p v u := hs _ _ _

theorem partialInverseMetric_positive
    (hpos : ∀ p : N, ∀ u : TangentSpace I p, u ≠ 0 → 0 < g p u u)
    (p : M) (hp : p ∈ e.target) (u : TangentSpace I p) (hu : u ≠ 0) :
    0 < partialInverseMetric I e g p u u := by
  have hlocal := e.symm.isLocalDiffeomorphAt I I ∞ hp
  let hD := hlocal.mfderivToContinuousLinearEquiv (by simp)
  apply hpos
  intro hzero
  apply hu
  exact hD.injective (hzero.trans (map_zero _).symm)

theorem partialInverseMetric_quadratic_smoothOn
    (hq : ContMDiff I.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle I N => g z.proj z.2 z.2)) :
    ContMDiffOn I.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle I M => partialInverseMetric I e g z.proj z.2 z.2)
      {z | z.proj ∈ e.target} := by
  have ht := e.contMDiffOn_invFun.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    e.open_target.uniqueMDiffOn
  apply (hq.comp_contMDiffOn ht).congr
  intro z hz
  have hfc := (e.contMDiffOn_invFun z.proj hz).contMDiffAt (e.open_target.mem_nhds hz)
  have hfd := hfc.mdifferentiableAt (by simp)
  simp only [Function.comp_apply]
  rw [tangentMapWithin_eq_tangentMap (e.open_target.uniqueMDiffOn z.proj hz) hfd]
  rfl

theorem partialInverseMetric_actual_readback (q : N) (hq : q ∈ e.source)
    (u v : TangentSpace I q) :
    partialInverseMetric I e g (e q) (mfderiv I I e q u)
      (mfderiv I I e q v) = g q u v := by
  change (N → (E →L[ℝ] E →L[ℝ] ℝ)) at g
  have he := (e.contMDiffOn_toFun q hq).contMDiffAt (e.open_source.mem_nhds hq)
  have hi : ContMDiffAt I I ∞ (e.symm : M → N) (e q) :=
    (e.contMDiffOn_invFun (e q) (e.map_source hq)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hq))
  have hleft : e.symm ∘ e =ᶠ[𝓝 q] id := by
    filter_upwards [e.open_source.mem_nhds hq] with y hy
    exact e.left_inv hy
  have hD : ((mfderiv I I (e.symm : M → N) (e q)).comp
      (mfderiv I I (e : N → M) q) : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
    calc
      _ = mfderiv I I ((e.symm : M → N) ∘ (e : N → M)) q :=
        (mfderiv_comp q (hi.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))).symm
      _ = mfderiv I I (id : N → N) q := hleft.mfderiv_eq
      _ = ContinuousLinearMap.id ℝ E := mfderiv_id
  change g (e.symm (e q))
    ((mfderiv I I e.symm (e q)) ((mfderiv I I e q) u))
    ((mfderiv I I e.symm (e q)) ((mfderiv I I e q) v)) = g q u v
  have hq' : (e.symm : M → N) ((e : N → M) q) = q := e.left_inv hq
  have hg := congrArg (fun p : N => (g p : E →L[ℝ] E →L[ℝ] ℝ)) hq'
  exact (congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ =>
      A ((mfderiv I I e.symm (e q)) ((mfderiv I I e q) u))
        ((mfderiv I I e.symm (e q)) ((mfderiv I I e q) v))) hg).trans
    (congrArg₂ (fun a b => g q a b)
      (congrArg (fun A => A u) hD) (congrArg (fun A => A v) hD))

#print axioms partialInverseMetric_positive
#print axioms partialInverseMetric_quadratic_smoothOn
#print axioms partialInverseMetric_actual_readback
end KnotHolonomy.ContractRevision20261110.SourcePartialMetricPullback001
