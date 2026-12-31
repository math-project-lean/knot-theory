import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeMinimalHessian
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! The actual minimal native Hessian has a dense domain and admits the proved
nonzero reference stabilizer with zero output. Its self-adjointness is not assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection
open ReferenceConnection

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)

/-- Density of the actual compact smooth core follows from its proved test separation. -/
theorem compactCoreToH_denseRange : DenseRange (compactCoreToH K z₀ hnu) := by
  let S : Submodule ℝ (H K nu) := LinearMap.range (compactCoreToH K z₀ hnu)
  have ho : Sᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro w hw
    change w = 0
    apply compactSmoothCore_separates K hnu z₀
    intro u hu
    exact (S.mem_orthogonal' w).mp hw _ ⟨⟨u, hu⟩, rfl⟩
  have ht : S.topologicalClosure = ⊤ := S.topologicalClosure_eq_top_iff.mpr ho
  have he := congrArg (fun T : Submodule ℝ (H K nu) => (T : Set (H K nu))) ht
  change Dense (S : Set (H K nu))
  rw [dense_iff_closure_eq]
  simpa only [Submodule.topologicalClosure_coe, Submodule.top_coe] using he

variable (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

theorem compactHessianOperator_dense_domain :
    Dense ((compactHessianOperator K hnu z₀ A hA hreg).domain : Set (H K nu)) := by
  apply Dense.mono ?_ (compactCoreToH_denseRange K hnu z₀)
  rintro x ⟨u, rfl⟩
  apply LinearPMap.mem_domain_of_mem_graph (y := compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u))
  rw [compactHessianOperator_graph]
  exact ⟨u, rfl⟩

/-- The genuine minimal graph closure is densely defined in the unchanged fixed H. -/
theorem minimalHessian_dense_domain : Dense ((minimalHessian K hnu z₀ A hA hreg).domain : Set (H K nu)) :=
  Dense.mono (compactHessianOperator K hnu z₀ A hA hreg).le_closure.1
    (compactHessianOperator_dense_domain K hnu z₀ A hA hreg)

/-- Exact admission of the existing reference H value in the actual minimal domain, with output zero. -/
theorem referenceStabilizerH_minimal_domain (omega : ℝ) :
    let T := minimalHessian K hnu z₀ (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega)
    ∃ h : referenceStabilizerH K hnu z₀ ∈ T.domain, T ⟨referenceStabilizerH K hnu z₀, h⟩ = 0 := by
  dsimp only
  let T := minimalHessian K hnu z₀ (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega)
  have hg : (referenceStabilizerH K hnu z₀, (0 : H K nu)) ∈ T.graph := by
    change (referenceStabilizerH K hnu z₀, 0) ∈ (T.graph : Set (H K nu × H K nu))
    rw [show (T.graph : Set (H K nu × H K nu)) = _ from minimalHessian_graph K hnu z₀ _ _ _]
    exact referenceStabilizerH_mem_closedCompactHessianGraph K hnu z₀ omega
  have hd := LinearPMap.mem_domain_of_mem_graph hg
  exact ⟨hd, ((LinearPMap.image_iff hd).mpr hg).symm⟩

/-- A literal nonzero null vector of the actual densely defined minimal closed reference Hessian. -/
theorem exists_nonzero_reference_minimal_kernel (omega : ℝ) (b : Complement K) :
    let T := minimalHessian K hnu z₀ (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega)
    ∃ u : T.domain, (u : H K nu) ≠ 0 ∧ T u = 0 := by
  obtain ⟨h, he⟩ := referenceStabilizerH_minimal_domain K hnu z₀ omega
  exact ⟨⟨referenceStabilizerH K hnu z₀, h⟩, referenceStabilizerH_ne_zero K hnu z₀ b, he⟩

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
