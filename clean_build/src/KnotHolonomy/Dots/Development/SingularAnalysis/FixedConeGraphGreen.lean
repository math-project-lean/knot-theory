import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeSmoothCore
import KnotHolonomy.Dots.Development.SphereIntegration.ConeHessianGreen

/-! Ordinary compact Green transferred to the exact fixed H and extended to
the literal compact graph closure by continuity of its Hilbert pairing. -/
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

/-- Actual compact-core symmetry in H, derived from the genuine ordinary cone-volume Green identity. -/
theorem compactHessianGraph_green {r s : H K nu × H K nu}
    (hr : r ∈ compactHessianGraph K hnu z₀ A hA hreg)
    (hs : s ∈ compactHessianGraph K hnu z₀ A hA hreg) :
    ⟪r.2, s.1⟫_ℝ = ⟪r.1, s.2⟫_ℝ := by
  obtain ⟨u, hu, rfl⟩ := hr
  obtain ⟨v, hv, rfl⟩ := hs
  rw [toH_inner K hnu.ne', toH_inner K hnu.ne']
  exact (nativeConeExtendedHessian_Green K hnu z₀ A hA hreg u v hu hv).2.2

/-- Closure in the first graph factor preserves the same ordinary pairing identity. -/
theorem closedCompactHessianGraph_green_test {r s : H K nu × H K nu}
    (hr : r ∈ closedCompactHessianGraph K hnu z₀ A hA hreg)
    (hs : s ∈ compactHessianGraph K hnu z₀ A hA hreg) :
    ⟪r.2, s.1⟫_ℝ = ⟪r.1, s.2⟫_ℝ := by
  have hc : IsClosed {r : H K nu × H K nu | ⟪r.2, s.1⟫_ℝ = ⟪r.1, s.2⟫_ℝ} :=
    isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)
  exact closure_minimal (fun r hr => compactHessianGraph_green K hnu z₀ A hA hreg hr hs) hc hr

/-- Symmetry of the actual closed relation, prior to any domain identification. -/
theorem closedCompactHessianGraph_green {r s : H K nu × H K nu}
    (hr : r ∈ closedCompactHessianGraph K hnu z₀ A hA hreg)
    (hs : s ∈ closedCompactHessianGraph K hnu z₀ A hA hreg) :
    ⟪r.2, s.1⟫_ℝ = ⟪r.1, s.2⟫_ℝ := by
  have hc : IsClosed {s : H K nu × H K nu | ⟪r.2, s.1⟫_ℝ = ⟪r.1, s.2⟫_ℝ} :=
    isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)
  exact closure_minimal (fun s hs => closedCompactHessianGraph_green_test K hnu z₀ A hA hreg hr hs) hc hs

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
