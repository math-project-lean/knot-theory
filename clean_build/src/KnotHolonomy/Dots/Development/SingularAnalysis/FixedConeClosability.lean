import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeTestSeparation
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeGraphGreen
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeReferenceGraph

/-! Actual single-valuedness of the compact native Hessian graph closure.
Ordinary Green and genuine compact-test separation supply closability. This
still identifies no self-adjoint singular extension or common family domain. -/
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
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

/-- The genuine closed compact-core relation has only one output for every actual H input. -/
theorem closedCompactHessianGraph_singleValued {x y z : H K nu}
    (hy : (x, y) ∈ closedCompactHessianGraph K hnu z₀ A hA hreg)
    (hz : (x, z) ∈ closedCompactHessianGraph K hnu z₀ A hA hreg) : y = z := by
  apply sub_eq_zero.mp
  apply compactSmoothCore_separates K hnu z₀
  intro u hu
  let s : H K nu × H K nu :=
    (toH K nu z₀ (smoothNativeField K u) (smoothNativeField_memL2 K hnu z₀ u hu),
      toH K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u))
        (compactHessian_output_memL2 K hnu z₀ A hA hreg u hu))
  have hs : s ∈ compactHessianGraph K hnu z₀ A hA hreg := ⟨u, hu, rfl⟩
  have hey := closedCompactHessianGraph_green_test K hnu z₀ A hA hreg hy hs
  have hez := closedCompactHessianGraph_green_test K hnu z₀ A hA hreg hz hs
  change ⟪y, s.1⟫_ℝ = ⟪x, s.2⟫_ℝ at hey
  change ⟪z, s.1⟫_ℝ = ⟪x, s.2⟫_ℝ at hez
  change ⟪y-z, s.1⟫_ℝ = 0
  rw [inner_sub_left, hey, hez, sub_self]

/-- The actual zero-input criterion for closability, with no assumed weak-domain uniqueness. -/
theorem closedCompactHessianGraph_zero_input {y : H K nu}
    (hy : (0, y) ∈ closedCompactHessianGraph K hnu z₀ A hA hreg) : y = 0 := by
  apply compactSmoothCore_separates K hnu z₀
  intro u hu
  let s : H K nu × H K nu :=
    (toH K nu z₀ (smoothNativeField K u) (smoothNativeField_memL2 K hnu z₀ u hu),
      toH K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u))
        (compactHessian_output_memL2 K hnu z₀ A hA hreg u hu))
  have hs : s ∈ compactHessianGraph K hnu z₀ A hA hreg := ⟨u, hu, rfl⟩
  have he := closedCompactHessianGraph_green_test K hnu z₀ A hA hreg hy hs
  change ⟪y, s.1⟫_ℝ = ⟪(0 : H K nu), s.2⟫_ℝ at he
  simpa only [inner_zero_left] using he

/-- A convergent actual compact graph sequence cannot leave a nonzero output above zero. -/
theorem compactHessianGraph_closable {f : ℕ → H K nu × H K nu} {y : H K nu}
    (hf : ∀ n, f n ∈ compactHessianGraph K hnu z₀ A hA hreg)
    (ht : Tendsto f atTop (𝓝 (0, y))) : y = 0 :=
  closedCompactHessianGraph_zero_input K hnu z₀ A hA hreg
    (mem_closure_of_tendsto ht (Eventually.of_forall hf))

/-- The admitted actual reference class has uniquely zero output in this closed compact-core relation. -/
theorem referenceStabilizerH_closedCompact_output_eq_zero (omega : ℝ) {y : H K nu}
    (hy : (referenceStabilizerH K hnu z₀, y) ∈ closedCompactHessianGraph K hnu z₀
      (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
      (referenceConnection_contMDiff K omega)) : y = 0 :=
  closedCompactHessianGraph_singleValued K hnu z₀ _ _ _ hy
    (referenceStabilizerH_mem_closedCompactHessianGraph K hnu z₀ omega)

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
