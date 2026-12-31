import KnotHolonomy.Dots.Development.FixedConeBridge.NativeGraphDomain

/-!
# Conditional bounded perturbation transfer on the actual native compact core

The input `V` is an actual bounded map on the unchanged native H, together with
an explicit equality on every genuine compact native test.  The conclusion is
literal equality of the pre-existing minimal domains and quantitative graph
norm equivalence.  Constructing V from a connection coefficient is separate.
In particular this file does not treat the unbounded meridional 1/r term and
does not prove the real-holonomy common-domain or maximal=minimal theorem.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SingularAnalysis.FixedCone SphereIntegration GaugeGeometry ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection

/-- The actual bounded graph shear preserves the first H coordinate. -/
def nativeGraphShear (K : Representative) (nu : ℝ) (V : H K nu →L[ℝ] H K nu) :
    (H K nu × H K nu) ≃L[ℝ] (H K nu × H K nu) :=
  (ContinuousLinearEquiv.refl ℝ (H K nu)).skewProd
    (ContinuousLinearEquiv.refl ℝ (H K nu)) V

@[simp] theorem nativeGraphShear_apply (K : Representative) (nu : ℝ)
    (V : H K nu →L[ℝ] H K nu) (x : H K nu × H K nu) :
    nativeGraphShear K nu V x = (x.1, x.2 + V x.1) := rfl

@[simp] theorem nativeGraphShear_symm_apply (K : Representative) (nu : ℝ)
    (V : H K nu →L[ℝ] H K nu) (x : H K nu × H K nu) :
    (nativeGraphShear K nu V).symm x = (x.1, x.2 - V x.1) := rfl

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (A' : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA' : ∀ p v, A' p v ∈ su2)
  (hreg' : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A' z.proj z.2))

theorem nativeClosedGraph_eq_core_closure :
    nativeClosedGraph K hnu z₀ A hA hreg =
      (compactHessianGraphSubmodule K z₀ hnu A hA hreg).closure := by
  apply ClosedSubmodule.toSubmodule_injective
  exact minimalHessian_graph_submodule K hnu z₀ A hA hreg

/-- Exact graph transfer on the fixed genuine compact core, before taking any closure. -/
theorem native_compact_graph_map_of_core_bounded_difference
    (V : H K nu →L[ℝ] H K nu)
    (hcore : ∀ u : compactSmoothCore K nu z₀,
      compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A' hA' hreg' u) =
        compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u) +
          V (compactCoreToH K z₀ hnu u)) :
    compactHessianGraphSubmodule K z₀ hnu A' hA' hreg' =
      (compactHessianGraphSubmodule K z₀ hnu A hA hreg).map
        (nativeGraphShear K nu V).toLinearMap := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨_,⟨u,rfl⟩,?_⟩
    exact Prod.ext rfl (hcore u).symm
  · rintro ⟨y,⟨u,rfl⟩,rfl⟩
    exact ⟨u,Prod.ext rfl (hcore u)⟩

/-- The old native minimal graphs are related by the same bounded shear. -/
theorem native_minimal_graph_map_of_core_bounded_difference
    (V : H K nu →L[ℝ] H K nu)
    (hcore : ∀ u : compactSmoothCore K nu z₀,
      compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A' hA' hreg' u) =
        compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u) +
          V (compactCoreToH K z₀ hnu u)) :
    nativeClosedGraph K hnu z₀ A' hA' hreg' =
      (nativeClosedGraph K hnu z₀ A hA hreg).mapEquiv (nativeGraphShear K nu V) := by
  rw [nativeClosedGraph_eq_core_closure, nativeClosedGraph_eq_core_closure,
    native_compact_graph_map_of_core_bounded_difference K hnu z₀ A hA hreg A' hA' hreg' V hcore,
    ClosedSubmodule.closure_map_eq_mapEquiv_closure]

/-- Literal equality of native minimal domains, conditional on the displayed bounded core difference. -/
theorem native_minimal_domain_eq_of_core_bounded_difference
    (V : H K nu →L[ℝ] H K nu)
    (hcore : ∀ u : compactSmoothCore K nu z₀,
      compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A' hA' hreg' u) =
        compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u) +
          V (compactCoreToH K z₀ hnu u)) :
    (minimalHessian K hnu z₀ A' hA' hreg').domain =
      (minimalHessian K hnu z₀ A hA hreg).domain := by
  have hg := native_minimal_graph_map_of_core_bounded_difference
    K hnu z₀ A hA hreg A' hA' hreg' V hcore
  ext x
  rw [LinearPMap.mem_domain_iff, LinearPMap.mem_domain_iff]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨y - V x,?_⟩
    change (x,y) ∈ nativeClosedGraph K hnu z₀ A' hA' hreg' at hy
    rw [hg, ClosedSubmodule.mem_mapEquiv_iff] at hy
    exact hy
  · rintro ⟨y,hy⟩
    refine ⟨y + V x,?_⟩
    change (x,y + V x) ∈ nativeClosedGraph K hnu z₀ A' hA' hreg'
    rw [hg, ClosedSubmodule.mem_mapEquiv_iff]
    change (x,(y + V x) - V x) ∈ (minimalHessian K hnu z₀ A hA hreg).graph
    simpa only [add_sub_cancel_right] using hy

/-- The unchanged minimal partial-map outputs satisfy the same explicit bounded difference. -/
theorem native_minimal_output_of_core_bounded_difference
    (V : H K nu →L[ℝ] H K nu)
    (hcore : ∀ u : compactSmoothCore K nu z₀,
      compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A' hA' hreg' u) =
        compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u) +
          V (compactCoreToH K z₀ hnu u))
    (x : H K nu)
    (hx : x ∈ (minimalHessian K hnu z₀ A hA hreg).domain)
    (hx' : x ∈ (minimalHessian K hnu z₀ A' hA' hreg').domain) :
    minimalHessian K hnu z₀ A' hA' hreg' ⟨x,hx'⟩ =
      minimalHessian K hnu z₀ A hA hreg ⟨x,hx⟩ + V x := by
  have hm : (x,minimalHessian K hnu z₀ A hA hreg ⟨x,hx⟩ + V x) ∈
      nativeClosedGraph K hnu z₀ A' hA' hreg' := by
    rw [native_minimal_graph_map_of_core_bounded_difference
      K hnu z₀ A hA hreg A' hA' hreg' V hcore, ClosedSubmodule.mem_mapEquiv_iff]
    change (x,(minimalHessian K hnu z₀ A hA hreg ⟨x,hx⟩ + V x) - V x) ∈
      (minimalHessian K hnu z₀ A hA hreg).graph
    simpa only [add_sub_cancel_right] using
      (minimalHessian K hnu z₀ A hA hreg).mem_graph ⟨x,hx⟩
  exact ((LinearPMap.image_iff hx').mpr hm).symm

private theorem graph_norm_add_bound (V : H K nu →L[ℝ] H K nu) (x y : H K nu) :
    max ‖x‖ ‖y + V x‖ ≤ (1 + ‖V‖) * max ‖x‖ ‖y‖ := by
  have hx : ‖x‖ ≤ max ‖x‖ ‖y‖ := le_max_left _ _
  have hy : ‖y‖ ≤ max ‖x‖ ‖y‖ := le_max_right _ _
  have hm : 0 ≤ max ‖x‖ ‖y‖ := (norm_nonneg x).trans hx
  have hV : 0 ≤ ‖V‖ := norm_nonneg V
  have hv := V.le_opNorm x
  have hvx := mul_le_mul_of_nonneg_left hx hV
  apply max_le
  · nlinarith
  · have h := norm_add_le y (V x)
    nlinarith

/-- Quantitative two-sided graph norm comparison, on the original literal native domains. -/
theorem native_minimal_graph_norm_equiv_of_core_bounded_difference
    (V : H K nu →L[ℝ] H K nu)
    (hcore : ∀ u : compactSmoothCore K nu z₀,
      compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A' hA' hreg' u) =
        compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u) +
          V (compactCoreToH K z₀ hnu u))
    (x : H K nu)
    (hx : x ∈ (minimalHessian K hnu z₀ A hA hreg).domain)
    (hx' : x ∈ (minimalHessian K hnu z₀ A' hA' hreg').domain) :
    max ‖x‖ ‖minimalHessian K hnu z₀ A' hA' hreg' ⟨x,hx'⟩‖ ≤
        (1 + ‖V‖) * max ‖x‖ ‖minimalHessian K hnu z₀ A hA hreg ⟨x,hx⟩‖ ∧
      max ‖x‖ ‖minimalHessian K hnu z₀ A hA hreg ⟨x,hx⟩‖ ≤
        (1 + ‖V‖) * max ‖x‖ ‖minimalHessian K hnu z₀ A' hA' hreg' ⟨x,hx'⟩‖ := by
  rw [native_minimal_output_of_core_bounded_difference
    K hnu z₀ A hA hreg A' hA' hreg' V hcore x hx hx']
  constructor
  · exact graph_norm_add_bound K V x _
  · simpa only [neg_apply, norm_neg, add_neg_cancel_right] using
      graph_norm_add_bound K (-V) x (minimalHessian K hnu z₀ A hA hreg ⟨x,hx⟩ + V x)

end KnotHolonomy.Dots.Development.FixedConeBridge
