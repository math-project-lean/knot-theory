import KnotHolonomy.Dots.Development.SphereIntegration.ConeCurlGreenIntegral
import KnotHolonomy.Dots.Development.SphereIntegration.ConeHessianSupport

/-! Formal compact-support Green identity in the existing physical fixed-cone fiber pairing. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Module Manifold Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

/-- The frame expression is exactly the existing intrinsic physical colored cometric. -/
theorem nativeConeOneFormInner_eq_coloredCometric (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (a b : FixedCone.NativeOneForm K p) :
    nativeConeOneFormInner K nu z₀ p a b = FixedCone.coloredCometric K nu z₀ p a b :=
  (FixedCone.coloredCometric_frame K hnu z₀ p a b).symm

theorem nativeConeOneFormInner_symm (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) (a b : FixedCone.NativeOneForm K p) :
    nativeConeOneFormInner K nu z₀ p a b = nativeConeOneFormInner K nu z₀ p b a := by
  apply Finset.sum_congr rfl
  intro i _
  exact real_inner_comm _ _

/-- Compactness in the actual fixed Hilbert coordinates gives compact native gauge and coordinate components. -/
theorem nativeConePair_components_hasCompactSupport (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (u : ConeSmoothSection K HilbertSU2 × ConeSmoothOneForm K HilbertSU2)
    (hs : HasCompactSupport (fun p => FixedCone.fiberCoordinates K nu z₀ p (u.1 p, u.2 p))) :
    HasCompactSupport (fun p => u.1 p) ∧ ∀ i : Fin 3, HasCompactSupport
      (fun p => u.2 p (complementCoordinateFrame K z₀ p (Pi.single i 1))) := by
  have hz (p : Complement K) (hp : FixedCone.fiberCoordinates K nu z₀ p (u.1 p, u.2 p) = 0) :
      (u.1 p, u.2 p) = (0, 0) := by
    have he := FixedCone.fiberReconstruct_coordinates K hnu z₀ p (u.1 p, u.2 p)
    rw [hp] at he
    have hzero : FixedCone.fiberReconstruct K nu z₀ p 0 = (0, 0) := by
      simp [FixedCone.fiberReconstruct]
    exact he.symm.trans hzero
  constructor
  · apply hs.mono
    intro p hp
    contrapose! hp
    simp only [mem_support, not_not] at hp ⊢
    exact congrArg Prod.fst (hz p hp)
  · intro i
    apply hs.mono
    intro p hp
    contrapose! hp
    simp only [mem_support, not_not] at hp ⊢
    have ha := congrArg Prod.snd (hz p hp)
    change u.2 p = 0 at ha
    rw [ha, zero_apply]

/-- Exact block evaluation in the existing physical pairing, with the manuscript's gauge signs. -/
theorem nativeConeExtendedHessian_pairing (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u v : ConeSmoothSection K HilbertSU2 × ConeSmoothOneForm K HilbertSU2) (p : Complement K) :
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
    let B := nativeConeExtendedHessian K hnu z₀ A hA hreg
    FixedCone.extendedInner K nu z₀ p (u.1 p, u.2 p) ((B v).1 p, (B v).2 p) =
      ⟪u.1 p, coneSmoothCoordinateDivergence K hnu z₀ cov hcov v.2 p⟫_ℝ -
        nativeConeOneFormInner K nu z₀ p (nativeSmoothD0 cov hcov v.1 p) (u.2 p) +
        nativeConeOneFormInner K nu z₀ p (u.2 p) (nativeSmoothHodgeD1 K hnu z₀ cov hcov v.2 p) := by
  dsimp only
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  change ⟪u.1 p, coneSmoothCoordinateDivergence K hnu z₀ cov hcov v.2 p⟫_ℝ + FixedCone.coloredCometric K nu z₀ p (u.2 p)
    (-nativeSmoothD0 cov hcov v.1 p + nativeSmoothHodgeD1 K hnu z₀ cov hcov v.2 p) = _
  rw [← nativeConeOneFormInner_eq_coloredCometric K hnu]
  have hadd (a b c : FixedCone.NativeOneForm K p) :
      nativeConeOneFormInner K nu z₀ p a (-b + c) =
      -nativeConeOneFormInner K nu z₀ p a b + nativeConeOneFormInner K nu z₀ p a c := by
    simp only [nativeConeOneFormInner, add_apply, neg_apply, inner_add_right,
      inner_neg_right, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hadd, nativeConeOneFormInner_symm K nu z₀ p (u.2 p) (nativeSmoothD0 cov hcov v.1 p)]
  ring

/-- Full formal Green symmetry of the constructed native spatial block on the actual physical compact core.
This is an ordinary cone-volume identity; no closed or self-adjoint domain is inferred. -/
theorem nativeConeExtendedHessian_Green (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u v : ConeSmoothSection K HilbertSU2 × ConeSmoothOneForm K HilbertSU2)
    (hu : HasCompactSupport (fun p => FixedCone.fiberCoordinates K nu z₀ p (u.1 p, u.2 p)))
    (hv : HasCompactSupport (fun p => FixedCone.fiberCoordinates K nu z₀ p (v.1 p, v.2 p))) :
    let B := nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg
    let L := fun p => FixedCone.extendedInner K nu z₀ p ((B u).1 p, (B u).2 p) (v.1 p, v.2 p)
    let R := fun p => FixedCone.extendedInner K nu z₀ p (u.1 p, u.2 p) ((B v).1 p, (B v).2 p)
    Integrable L (patchedConeMeasure K nu) ∧ Integrable R (patchedConeMeasure K nu) ∧
      (∫ p, L p ∂patchedConeMeasure K nu) = ∫ p, R p ∂patchedConeMeasure K nu := by
  dsimp only
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  let B := nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg
  let μ := patchedConeMeasure K nu
  let fA := fun p => nativeConeOneFormInner K nu z₀ p (nativeSmoothD0 cov hcov u.1 p) (v.2 p)
  let fB := fun p => nativeConeOneFormInner K nu z₀ p (nativeSmoothD0 cov hcov v.1 p) (u.2 p)
  let gA := fun p => ⟪u.1 p, coneSmoothCoordinateDivergence K hnu.ne' z₀ cov hcov v.2 p⟫_ℝ
  let gB := fun p => ⟪v.1 p, coneSmoothCoordinateDivergence K hnu.ne' z₀ cov hcov u.2 p⟫_ℝ
  let cA := fun p => nativeConeOneFormInner K nu z₀ p (u.2 p) (nativeSmoothHodgeD1 K hnu.ne' z₀ cov hcov v.2 p)
  let cB := fun p => nativeConeOneFormInner K nu z₀ p (v.2 p) (nativeSmoothHodgeD1 K hnu.ne' z₀ cov hcov u.2 p)
  obtain ⟨hu0, hu1⟩ := nativeConePair_components_hasCompactSupport K hnu.ne' z₀ u hu
  obtain ⟨hv0, _⟩ := nativeConePair_components_hasCompactSupport K hnu.ne' z₀ v hv
  obtain ⟨hAf, hAg, hAe⟩ := nativeConeGaugeGreen_integral K hnu z₀ A hA hreg u.1 v.2 hu0
  obtain ⟨hBf, hBg, hBe⟩ := nativeConeGaugeGreen_integral K hnu z₀ A hA hreg v.1 u.2 hv0
  obtain ⟨hCf, hCg, hCe⟩ := nativeConeCurlGreen_integral K hnu z₀ A hA hreg u.2 v.2 hu1
  change Integrable fA μ at hAf
  change Integrable gA μ at hAg
  change Integrable fB μ at hBf
  change Integrable gB μ at hBg
  change Integrable cA μ at hCf
  change Integrable cB μ at hCg
  change (∫ p, fA p ∂μ) = -(∫ p, gA p ∂μ) at hAe
  change (∫ p, fB p ∂μ) = -(∫ p, gB p ∂μ) at hBe
  change (∫ p, cA p ∂μ) = ∫ p, cB p ∂μ at hCe
  have hR : (fun p => FixedCone.extendedInner K nu z₀ p (u.1 p, u.2 p) ((B v).1 p, (B v).2 p)) =
      (fun p => gA p - fB p + cA p) := by
    funext p
    exact nativeConeExtendedHessian_pairing K hnu.ne' z₀ A hA hreg u v p
  have hL : (fun p => FixedCone.extendedInner K nu z₀ p ((B u).1 p, (B u).2 p) (v.1 p, v.2 p)) =
      (fun p => gB p - fA p + cB p) := by
    funext p
    calc
      _ = FixedCone.extendedInner K nu z₀ p (v.1 p, v.2 p) ((B u).1 p, (B u).2 p) := by
        rw [← FixedCone.fiberCoordinates_inner K hnu.ne', ← FixedCone.fiberCoordinates_inner K hnu.ne']
        exact real_inner_comm _ _
      _ = _ := nativeConeExtendedHessian_pairing K hnu.ne' z₀ A hA hreg v u p
  rw [hL, hR]
  refine ⟨(hBg.sub hAf).add hCg, (hAg.sub hBf).add hCf, ?_⟩
  change (∫ p, gB p - fA p + cB p ∂μ) = ∫ p, gA p - fB p + cA p ∂μ
  rw [integral_add (f := fun p => gB p - fA p) (hBg.sub hAf) hCg,
    integral_add (f := fun p => gA p - fB p) (hAg.sub hBf) hCf,
    integral_sub hBg hAf, integral_sub hAg hBf]
  rw [hAe, hBe, hCe]
  ring

end KnotHolonomy.Dots.Development.SphereIntegration
