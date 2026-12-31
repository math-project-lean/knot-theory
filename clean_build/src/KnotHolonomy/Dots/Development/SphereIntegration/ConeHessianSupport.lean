import KnotHolonomy.Dots.Development.SphereIntegration.ConeHessianLocality
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeFibers

/-! Support preservation in the existing physical coefficient representation.
No model tangent coefficients or new normed carrier are substituted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

theorem nativeConeExtendedHessian_tsupport (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u : ConeSmoothSection K HilbertSU2 × ConeSmoothOneForm K HilbertSU2) :
    tsupport (fun p => FixedCone.fiberCoordinates K nu z₀ p
      ((nativeConeExtendedHessian K hnu z₀ A hA hreg u).1 p,
        (nativeConeExtendedHessian K hnu z₀ A hA hreg u).2 p)) ⊆
      tsupport (fun p => FixedCone.fiberCoordinates K nu z₀ p (u.1 p, u.2 p)) := by
  apply closure_minimal ?_ (isClosed_tsupport _)
  intro p hp
  by_contra hn
  have he := notMem_tsupport_iff_eventuallyEq.mp hn
  have hz : ∀ᶠ q in 𝓝 p, u.1 q = 0 ∧ u.2 q = 0 := by
    filter_upwards [he] with q hq
    have hi := FixedCone.fiberReconstruct_coordinates K hnu z₀ q (u.1 q, u.2 q)
    change FixedCone.fiberCoordinates K nu z₀ q (u.1 q, u.2 q) = 0 at hq
    rw [hq] at hi
    have h0 : FixedCone.fiberReconstruct K nu z₀ q 0 = 0 := by
      simp [FixedCone.fiberReconstruct]
    rw [h0] at hi
    exact ⟨congrArg Prod.fst hi.symm, congrArg Prod.snd hi.symm⟩
  have hb := nativeConeExtendedHessian_locality K hnu z₀ A hA hreg u
    (hz.mono (fun _ h => h.1)) (hz.mono (fun _ h => h.2))
  apply hp
  change FixedCone.fiberCoordinates K nu z₀ p
    ((nativeConeExtendedHessian K hnu z₀ A hA hreg u).1 p,
      (nativeConeExtendedHessian K hnu z₀ A hA hreg u).2 p) = 0
  rw [hb.1, hb.2]
  simp [FixedCone.fiberCoordinates]

/-- The actual smooth block preserves compact support in the fixed physical coordinates. -/
theorem nativeConeExtendedHessian_hasCompactSupport (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u : ConeSmoothSection K HilbertSU2 × ConeSmoothOneForm K HilbertSU2)
    (hu : HasCompactSupport (fun p => FixedCone.fiberCoordinates K nu z₀ p (u.1 p, u.2 p))) :
    HasCompactSupport (fun p => FixedCone.fiberCoordinates K nu z₀ p
      ((nativeConeExtendedHessian K hnu z₀ A hA hreg u).1 p,
        (nativeConeExtendedHessian K hnu z₀ A hA hreg u).2 p)) := by
  apply HasCompactSupport.of_support_subset_isCompact hu
  exact (subset_tsupport _).trans (nativeConeExtendedHessian_tsupport K hnu z₀ A hA hreg u)

end KnotHolonomy.Dots.Development.SphereIntegration
