import KnotHolonomy.ContractRevision20261109.SourceCapPuncturedDensity
import KnotHolonomy.ContractRevision20261109.SourceMetricPullbackCalculus

/-! Equality and continuous extension of actual metric pullbacks on open
submanifolds. These lemmas keep the domain abstract while the callers
supply their literal original open sets and fields. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Manifold Filter Topology Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceOpenMetricEquality
open SourceOpenRestrictionCalculus

theorem symmetric_bilinear_eq_of_diagonal {V : Type*} [AddCommGroup V]
    [TopologicalSpace V] [Module ℝ V]
    (A B : V →L[ℝ] V →L[ℝ] ℝ)
    (hA : ∀ u v, A u v = A v u) (hB : ∀ u v, B u v = B v u)
    (hdiag : ∀ u, A u u = B u u) : A = B := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have h := hdiag (u+v)
  simp only [map_add,ContinuousLinearMap.add_apply] at h
  linarith only [h,hdiag u,hdiag v,hA u v,hB u v]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

theorem open_metric_eq_at (U : TopologicalSpace.Opens M)
    (A B : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) (y : U)
    (he : ∀ a b : TangentSpace I y,
      A y.val (mfderiv I I (Subtype.val : U → M) y a) (mfderiv I I (Subtype.val : U → M) y b) =
      B y.val (mfderiv I I (Subtype.val : U → M) y a) (mfderiv I I (Subtype.val : U → M) y b)) :
    A y.val = B y.val := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨a,ha⟩ := (open_inclusion_derivative_bijective I U y).2 u
  obtain ⟨b,hb⟩ := (open_inclusion_derivative_bijective I U y).2 v
  exact (congrArg₂ (fun a b => A y.val a b) ha hb).symm.trans
    ((he a b).trans (congrArg₂ (fun a b => B y.val a b) ha hb))

def openMetricQuadratic (U : TopologicalSpace.Opens M)
    (A : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (z : TangentBundle I U) : ℝ :=
  A z.proj.val (mfderiv I I (Subtype.val : U → M) z.proj z.2)
    (mfderiv I I (Subtype.val : U → M) z.proj z.2)

theorem open_metric_eq_of_dense (U : TopologicalSpace.Opens M)
    (A B : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hA : ∀ z u v, A z u v = A z v u) (hB : ∀ z u v, B z u v = B z v u)
    (hQA : Continuous (openMetricQuadratic I U A))
    (hQB : Continuous (openMetricQuadratic I U B))
    (s : Set M) (hs : Dense s)
    (he : ∀ z, z ∈ U → z ∈ s → ∀ u v, A z u v = B z u v)
    (z : M) (hz : z ∈ U) : A z = B z := by
  have hbase : Dense {y : U | y.val ∈ s} := hs.preimage U.isOpen.isOpenMap_subtype_val
  have htan : Dense {a : TangentBundle I U | a.proj.val ∈ s} :=
    hbase.preimage (FiberBundle.isOpenMap_proj _ _)
  have hclosed : IsClosed {a : TangentBundle I U |
      openMetricQuadratic I U A a = openMetricQuadratic I U B a} := isClosed_eq hQA hQB
  have hsub : {a : TangentBundle I U | a.proj.val ∈ s} ⊆
      {a | openMetricQuadratic I U A a = openMetricQuadratic I U B a} := by
    intro a ha
    exact he a.proj.val a.proj.property ha _ _
  have hall : ∀ a, openMetricQuadratic I U A a = openMetricQuadratic I U B a :=
    fun a => (closure_minimal hsub hclosed) (htan a)
  apply symmetric_bilinear_eq_of_diagonal (A z) (B z) (hA z) (hB z)
  intro u
  let y : U := ⟨z,hz⟩
  obtain ⟨a,ha⟩ := (open_inclusion_derivative_bijective I U y).2 u
  have h := hall (⟨y,a⟩ : TangentBundle I U)
  exact (congrArg (fun b => A z b b) ha).symm.trans
    (h.trans (congrArg (fun b => B z b b) ha))

#print axioms open_metric_eq_at
#print axioms open_metric_eq_of_dense
end KnotHolonomy.ContractRevision20261109.SourceOpenMetricEquality
