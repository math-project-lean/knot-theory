import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeMinimalDomain

/-! The actual maximal weak native Hessian as the ordinary Hilbert adjoint of
its genuine compact core, with an exact test-field graph characterization.
No equality with the minimal or chosen self-adjoint domain is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

/-- The genuine maximal weak realization on the actual fixed H and ordinary cone volume. -/
def maximalHessian : H K nu →ₗ.[ℝ] H K nu := (compactHessianOperator K hnu z₀ A hA hreg).adjoint

/-- Weak action is tested against the actual native smooth compact fields and their actual B outputs. -/
def nativeWeakHessianGraph : Set (H K nu × H K nu) :=
  {x | ∀ u : SmoothExtended K, ∀ hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u)),
    ⟪x.2, toH K nu z₀ (smoothNativeField K u) (smoothNativeField_memL2 K hnu z₀ u hu)⟫_ℝ =
      ⟪x.1, toH K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u))
        (compactHessian_output_memL2 K hnu z₀ A hA hreg u hu)⟫_ℝ}

/-- Exact native weak graph equality, with no postulated regularity or boundary conditions. -/
theorem maximalHessian_graph :
    ((maximalHessian K hnu z₀ A hA hreg).graph : Set (H K nu × H K nu)) =
      nativeWeakHessianGraph K hnu z₀ A hA hreg := by
  ext x
  rw [maximalHessian, LinearPMap.adjoint_graph_eq_graph_adjoint
    (compactHessianOperator_dense_domain K hnu z₀ A hA hreg), compactHessianOperator_graph]
  simp only [SetLike.mem_coe]
  rw [Submodule.mem_adjoint_iff]
  constructor
  · intro hx u hu
    have hm : (toH K nu z₀ (smoothNativeField K u) (smoothNativeField_memL2 K hnu z₀ u hu),
        toH K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u))
          (compactHessian_output_memL2 K hnu z₀ A hA hreg u hu)) ∈
        compactHessianGraphSubmodule K z₀ hnu A hA hreg := ⟨⟨u, hu⟩, rfl⟩
    have he := sub_eq_zero.mp (hx _ _ hm)
    rw [real_inner_comm x.1 _, real_inner_comm x.2 _] at he
    exact he.symm
  · intro hx a b hab
    have hab' : (a,b) ∈ compactHessianGraph K hnu z₀ A hA hreg := by
      rwa [← compactHessianGraphSubmodule_coe]
    obtain ⟨u, hu, he⟩ := hab'
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp only [Prod.fst, Prod.snd] at h1 h2
    rw [h1, h2]
    apply sub_eq_zero.mpr
    have h := hx u hu
    rw [real_inner_comm x.1 _, real_inner_comm x.2 _]
    exact h.symm

/-- Actual maximal weak domain membership is the existence of an H output satisfying these native tests. -/
theorem maximalHessian_domain_iff (x : H K nu) :
    x ∈ (maximalHessian K hnu z₀ A hA hreg).domain ↔
      ∃ y : H K nu, (x,y) ∈ nativeWeakHessianGraph K hnu z₀ A hA hreg := by
  rw [LinearPMap.mem_domain_iff]
  change (∃ y : H K nu, (x,y) ∈ ((maximalHessian K hnu z₀ A hA hreg).graph : Set (H K nu × H K nu))) ↔ _
  rw [maximalHessian_graph]

/-- Closedness is for the genuine ordinary Hilbert adjoint realization. -/
theorem maximalHessian_isClosed : (maximalHessian K hnu z₀ A hA hreg).IsClosed :=
  LinearPMap.adjoint_isClosed (compactHessianOperator_dense_domain K hnu z₀ A hA hreg)

/-- The proved minimal realization is contained in the actual maximal weak realization. -/
theorem minimalHessian_le_maximal :
    minimalHessian K hnu z₀ A hA hreg ≤ maximalHessian K hnu z₀ A hA hreg := by
  apply LinearPMap.le_of_le_graph
  intro x hx
  change x ∈ ((maximalHessian K hnu z₀ A hA hreg).graph : Set (H K nu × H K nu))
  rw [maximalHessian_graph]
  change x ∈ ((minimalHessian K hnu z₀ A hA hreg).graph : Set (H K nu × H K nu)) at hx
  rw [minimalHessian_graph] at hx
  intro u hu
  let s : H K nu × H K nu :=
    (toH K nu z₀ (smoothNativeField K u) (smoothNativeField_memL2 K hnu z₀ u hu),
      toH K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u))
        (compactHessian_output_memL2 K hnu z₀ A hA hreg u hu))
  have hs : s ∈ compactHessianGraph K hnu z₀ A hA hreg := ⟨u, hu, rfl⟩
  exact closedCompactHessianGraph_green_test K hnu z₀ A hA hreg (r := x) (s := s) hx hs

/-- The genuine maximal weak realization is densely defined, via the proved minimal inclusion. -/
theorem maximalHessian_dense_domain :
    Dense ((maximalHessian K hnu z₀ A hA hreg).domain : Set (H K nu)) :=
  Dense.mono (minimalHessian_le_maximal K hnu z₀ A hA hreg).1
    (minimalHessian_dense_domain K hnu z₀ A hA hreg)

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
