import KnotHolonomy.Dots.Development.FixedConeBridge.NativeSameHolonomyMaximal
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeGraphNormComparison

/-! The actual compact weak tests extend to the unchanged minimal graph by
its proved graph closure.  A separately proved minimal=maximal baseline is
therefore exactly the self-duality input needed for graph perturbation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SingularAnalysis.FixedCone SphereIntegration GaugeGeometry ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

/-- Ordinary maximal/minimal Green pairing on the literal original graph. -/
theorem native_maximal_minimal_graph_pairing (x y : H K nu)
    (hmax : (x,y) ∈ (maximalHessian K hnu z₀ A hA hreg).graph)
    (g : H K nu × H K nu)
    (hg : g ∈ (minimalHessian K hnu z₀ A hA hreg).graph) :
    ⟪y,g.1⟫_ℝ = ⟪x,g.2⟫_ℝ := by
  have hc : IsClosed {p : H K nu × H K nu | ⟪y,p.1⟫_ℝ = ⟪x,p.2⟫_ℝ} :=
    isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)
  have hw := (native_maximal_graph_iff_compact_core K hnu z₀ A hA hreg x y).mp hmax
  apply closure_minimal (t := {p : H K nu × H K nu | ⟪y,p.1⟫_ℝ = ⟪x,p.2⟫_ℝ})
    (s := Set.range (fun u : compactSmoothCore K nu z₀ =>
      (compactCoreToH K z₀ hnu u,
        compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u))))
    (by rintro _ ⟨u,rfl⟩; exact hw u) hc
  rw [← native_minimal_graph_eq_closure_core_range K hnu z₀ A hA hreg]
  exact hg

/-- The actual maximal realization is a formal adjoint of the actual minimal
realization, without asserting equality between them. -/
theorem native_maximal_isFormalAdjoint_minimal :
    (maximalHessian K hnu z₀ A hA hreg).IsFormalAdjoint
      (minimalHessian K hnu z₀ A hA hreg) := by
  intro u v
  exact native_maximal_minimal_graph_pairing K hnu z₀ A hA hreg u.val
    (maximalHessian K hnu z₀ A hA hreg u)
    ((maximalHessian K hnu z₀ A hA hreg).mem_graph u)
    (v.val,minimalHessian K hnu z₀ A hA hreg v)
    ((minimalHessian K hnu z₀ A hA hreg).mem_graph v)

/-- A proved original minimal=maximal baseline gives actual graph self-duality.
The baseline remains explicit until its analytic construction is completed. -/
theorem native_minimal_graph_selfdual_of_minimal_eq_maximal
    (hbase : minimalHessian K hnu z₀ A hA hreg = maximalHessian K hnu z₀ A hA hreg)
    (x y : H K nu)
    (hw : ∀ u : (minimalHessian K hnu z₀ A hA hreg).domain,
      ⟪y,u.val⟫_ℝ = ⟪x,minimalHessian K hnu z₀ A hA hreg u⟫_ℝ) :
    (x,y) ∈ (minimalHessian K hnu z₀ A hA hreg).graph := by
  rw [hbase]
  apply (native_maximal_graph_iff_compact_core K hnu z₀ A hA hreg x y).mpr
  intro u
  let g := nativeCompactCoreToGraph K hnu z₀ A hA hreg u
  have he := hw (nativeGraphToDomain K hnu z₀ A hA hreg g)
  have ho := nativeGraphOutput_eq_minimal K hnu z₀ A hA hreg g
  change ⟪y,nativeGraphValue K hnu z₀ A hA hreg g⟫_ℝ =
    ⟪x,minimalHessian K hnu z₀ A hA hreg
      ⟨nativeGraphValue K hnu z₀ A hA hreg g,
        nativeGraphValue_mem_domain K hnu z₀ A hA hreg g⟩⟫_ℝ at he
  rw [← ho] at he
  exact he

end KnotHolonomy.Dots.Development.FixedConeBridge
