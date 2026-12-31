import KnotHolonomy.Dots.Development.SingularAnalysis.RegularCoverUnrestrictedWeakTest

/-! The unrestricted covered weak equation in the genuine quotient-level
regular-source L2 representatives, on the unchanged physical RealForm fiber. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace ENNReal Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- Actual L2 values of the lifted maximal graph pair satisfy the genuine
covered weak equation against every smooth compact punctured-source test. -/
theorem maximalHessian_regularCoverL2_unrestricted_integral (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p w, A p w ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u g : H K (n : ℝ))
    (hw : (u,g) ∈ (maximalHessian K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ A hA hreg).graph)
    (F : nativeTubeSourceOpen K → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F)
    (hc : HasCompactSupport F) (hs : tsupport F ⊆ {x : nativeTubeSourceOpen K | ‖x.1.2‖ < R}) :
    Integrable (fun x => ⟪regularCoverL2Map K hn ell z₀ b hR g x,F x⟫_ℝ) (regularOpenSourceMeasure K R) ∧
    Integrable (fun x => ⟪regularCoverL2Map K hn ell z₀ b hR u x,
      nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA) F x⟫_ℝ)
      (regularOpenSourceMeasure K R) ∧
    (∫ x, ⟪regularCoverL2Map K hn ell z₀ b hR g x,F x⟫_ℝ ∂regularOpenSourceMeasure K R) =
    (∫ x, ⟪regularCoverL2Map K hn ell z₀ b hR u x,
      nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA) F x⟫_ℝ
      ∂regularOpenSourceMeasure K R) := by
  obtain ⟨hl,hr,he⟩ := maximalHessian_regularCover_unrestricted_integral K hn ell z₀ b hR A hA hreg u g hw F hF hc hs
  have eG : (fun x => ⟪regularCoverL2Map K hn ell z₀ b hR g x,F x⟫_ℝ) =ᵐ[regularOpenSourceMeasure K R]
      (fun x => ⟪regularCoverFunction K n ell z₀ g x,F x⟫_ℝ) :=
    (regularCoverLift_ae K hn ell z₀ b hR g).mono (fun x hx => congrArg (fun v => ⟪v,F x⟫_ℝ) hx)
  have eU : (fun x => ⟪regularCoverL2Map K hn ell z₀ b hR u x,
      nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA) F x⟫_ℝ) =ᵐ[
        regularOpenSourceMeasure K R] (fun x => ⟪regularCoverFunction K n ell z₀ u x,
      nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA) F x⟫_ℝ) :=
    (regularCoverLift_ae K hn ell z₀ b hR u).mono (fun x hx => congrArg (fun v => ⟪v,
      nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA) F x⟫_ℝ) hx)
  exact ⟨hl.congr eG.symm,hr.congr eU.symm,
    (integral_congr_ae eG).trans (he.trans (integral_congr_ae eU).symm)⟩

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
