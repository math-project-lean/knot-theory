import KnotHolonomy.Dots.Development.FixedConeBridge.NativeLargeIntegerCone

/-!
# Self-adjointness of the original native minimal Hessian

The adjoint of the original graph closure is identified with the original
maximal Hessian.  CP021's proved literal min=max theorem then supplies
self-adjointness in `LinearPMap`, on the unchanged native Hilbert space.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open FixedConeBridge KnotHolonomy.Analysis.SU2AngularConnection
attribute [local instance] LieRing.ofAssociativeRing

private theorem real_graph_adjoint_topologicalClosure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : Submodule ℝ (E × E)) : G.topologicalClosure.adjoint = G.adjoint := by
  ext x
  simp only [Submodule.mem_adjoint_iff]
  constructor
  · intro h a b hab
    exact h a b (G.le_topologicalClosure hab)
  · intro h a b hab
    let F : (E × E) → ℝ := fun p => ⟪p.2, x.1⟫_ℝ - ⟪p.1, x.2⟫_ℝ
    have hc : IsClosed {p : E × E | F p = 0} :=
      isClosed_eq ((continuous_snd.inner continuous_const).sub
        (continuous_fst.inner continuous_const)) continuous_const
    have hall : (G.topologicalClosure : Set (E × E)) ⊆ {p : E × E | F p = 0} := by
      rw [Submodule.topologicalClosure_coe]
      apply closure_minimal _ hc
      rintro ⟨u,v⟩ huv
      exact h u v huv
    exact hall hab

/-- Exact closure/adjoint transport for the original native operators.
This theorem has no min=max or self-adjointness hypothesis. -/
theorem native_minimalHessian_adjoint_eq_maximal
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) :
    (minimalHessian K hnu z₀ A hA hreg).adjoint =
      maximalHessian K hnu z₀ A hA hreg := by
  apply LinearPMap.eq_of_eq_graph
  change (minimalHessian K hnu z₀ A hA hreg).adjoint.graph =
    (compactHessianOperator K hnu z₀ A hA hreg).adjoint.graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint
      (minimalHessian_dense_domain K hnu z₀ A hA hreg),
    LinearPMap.adjoint_graph_eq_graph_adjoint
      (compactHessianOperator_dense_domain K hnu z₀ A hA hreg),
    minimalHessian_graph_submodule, compactHessianOperator_graph]
  exact real_graph_adjoint_topologicalClosure _

/-- The original minimal unbounded Hessian equals its ordinary Hilbert
adjoint on each real-residue native collar above the proved integer threshold.
The cone is fixed and the full longitude covector is retained. -/
theorem native_collared_minimal_adjoint_eq_self_of_integer_threshold
    (K : Representative) {n : ℕ} (hnu : 0 < (n : ℝ)) (z₀ : Circle)
    {a b omega : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1/2)
    (hlarge : max (1 / (b-a)) (1 / boundaryGap a b) < (n : ℝ))
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (homega : omega ∈ Icc a b)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (R : ℝ) (hR : 0 < R) (hcollar : NativeCollarNormalForm K A omega beta R) :
    (minimalHessian K hnu z₀ A hA hreg).adjoint =
      minimalHessian K hnu z₀ A hA hreg :=
  (native_minimalHessian_adjoint_eq_maximal K hnu z₀ A hA hreg).trans
    (native_collared_maximal_eq_minimal_of_integer_threshold K hnu z₀
      ha hab hb hlarge A hA hreg homega beta hbeta R hR hcollar)

/-- Native `LinearPMap` self-adjointness, as opposed to a property assigned
to a bounded graph-domain map. -/
theorem native_collared_minimal_isSelfAdjoint_of_integer_threshold
    (K : Representative) {n : ℕ} (hnu : 0 < (n : ℝ)) (z₀ : Circle)
    {a b omega : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1/2)
    (hlarge : max (1 / (b-a)) (1 / boundaryGap a b) < (n : ℝ))
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (homega : omega ∈ Icc a b)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (R : ℝ) (hR : 0 < R) (hcollar : NativeCollarNormalForm K A omega beta R) :
    IsSelfAdjoint (minimalHessian K hnu z₀ A hA hreg) :=
  LinearPMap.isSelfAdjoint_def.mpr
    (native_collared_minimal_adjoint_eq_self_of_integer_threshold K hnu z₀
      ha hab hb hlarge A hA hreg homega beta hbeta R hR hcollar)

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
