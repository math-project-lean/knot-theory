import KnotHolonomy.Dots.Development.SphereIntegration.ConeSmoothHessian

/-! Locality from the actual derivative-plus-adjoint formula and the genuine
Koszul exterior derivative. No locality certificate is added to the inputs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

/-- Actual real-valued-model derivative of a section that vanishes near the point. -/
theorem complement_mvfderiv_eq_zero_of_eventually_zero (K : Representative)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Complement K → V} {p : Complement K} (hf : f =ᶠ[𝓝 p] (0 : Complement K → V)) :
    mvfderiv (𝓡 3) f p = 0 := by
  unfold mvfderiv
  rw [hf.mfderiv_eq]
  simp [Pi.zero_def]

/-- The original A-dependent Hilbert connection is local at the zero germ. -/
theorem hilbertNativeConnection_eq_zero_of_eventually_zero (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    {f : Complement K → HilbertSU2} {p : Complement K}
    (hf : f =ᶠ[𝓝 p] (0 : Complement K → HilbertSU2)) :
    hilbertNativeAdjointConnection (𝓡 3) A hA f p = 0 := by
  have hp : f p = 0 := hf.eq_of_nhds
  ext u
  rw [hilbertNativeAdjointConnection_apply, complement_mvfderiv_eq_zero_of_eventually_zero K hf]
  simp [hp]

/-- Locality of genuine native D1, derived from its actual extension/Koszul formula. -/
theorem nativeSmoothD1_eq_zero_of_eventually_zero (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (α : ConeSmoothOneForm K HilbertSU2) {p : Complement K}
    (hα : ∀ᶠ q in 𝓝 p, α q = 0) :
    nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA) α p = 0 := by
  have hp : α p = 0 := hα.self_of_nhds
  have hv (v : TangentSpace (𝓡 3) p) :
      (fun q => α q (FiberBundle.extend (EuclideanSpace ℝ (Fin 3)) v q)) =ᶠ[𝓝 p]
        (0 : Complement K → HilbertSU2) := by
    filter_upwards [hα] with q hq
    simp [hq]
  ext u v
  rw [nativeSmoothD1_apply, nativeCovariantExteriorDerivative_apply_extend]
  rw [hilbertNativeConnection_eq_zero_of_eventually_zero K A hA (hv v),
    hilbertNativeConnection_eq_zero_of_eventually_zero K A hA (hv u)]
  simp [hp]

end KnotHolonomy.Dots.Development.SphereIntegration
