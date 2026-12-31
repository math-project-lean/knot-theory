import KnotHolonomy.Handoff20261011.BirthOriginalPhysicalExactCorrection
import KnotHolonomy.Dots.Development.SphereIntegration.ConeHessianGreen

/-!
# The actual flat native compact-core cross term

The original su2 flat complex and the already proved faithful color transport
give D1 D0 = 0 on arbitrary smooth sections of the actual Hilbert realization.
The original compact curl Green identity then kills the integrated cross term
between D0 sigma and star D1 B, with genuine integrability in patchedConeMeasure.

This is the missing compact-core input for the exact energy decomposition.
It does not yet extend degree projections to the closed graph or assert scalar
gauge PDE solvability. The literal Hessian sign remains (div B, -D0 sigma + star D1 B).
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Handoff20261011.NativeFlatCoreCrossTerm
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open FlatCorrespondence GaugeGeometry ManifoldConnections SphereIntegration
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection
open BirthOriginalCompactPhysicalCore BirthOriginalPhysicalClosedness
open BirthOriginalPhysicalExactCorrection
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

variable (K : Representative)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (hflat : ∀ p, complementCurvature K A p = 0)

include hflat

/-- Arbitrary smooth Hilbert gauge sections come from the same original smooth su2 carrier.
The actual original flat complex and exact D0/D1 transport kill the literal native star-D1 D0. -/
theorem nativeHilbertHodgeD1_D0_eq_zero_of_flat {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (σ : ConeSmoothSection K HilbertSU2) :
    nativeSmoothHodgeD1 K hnu z₀ (hilbertNativeAdjointConnection (𝓡 3) A hA)
      (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)
      (nativeSmoothD0 (hilbertNativeAdjointConnection (𝓡 3) A hA)
        (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) σ) = 0 := by
  let τ : ConeSmoothSection K su2 :=
    ⟨fun p => toActual (σ p),
      (contMDiff_trivial_section_iff (𝓡 3) su2 _).mpr
        (toActual.contDiff.comp_contMDiff
          ((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 σ).mp σ.contMDiff))⟩
  have hτ : originalPhysicalGauge K τ = σ := by
    apply ContMDiffSection.ext
    intro p
    change toActual.symm (toActual (σ p)) = σ p
    exact toActual.symm_apply_apply _
  have hd : complementOriginalSmoothD0 K A hA hreg τ ∈
      complementOriginalClosedOneForms K A hA :=
    complementOriginalSmoothD0_range_le_closed K A hA hreg hflat ⟨τ, rfl⟩
  have hclosed := originalPhysicalExtended_closed K A hA
    ⟨complementOriginalSmoothD0 K A hA hreg τ, hd⟩
  change nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA)
    (originalPhysicalExtended K (complementOriginalSmoothD0 K A hA hreg τ)).2 = 0 at hclosed
  rw [originalPhysicalExtended_D0 K A hA hreg τ, hτ] at hclosed
  apply ContMDiffSection.ext
  intro p
  apply ContinuousLinearMap.ext
  intro v
  rw [nativeSmoothHodgeD1_apply, hclosed]
  simp [patchedConeHodgeTwo_apply]

/-- The original native compact curl identity eliminates the actual D0/curl cross integral.
Only B needs compact coordinate support for this identity; no solution or domain is assumed. -/
theorem nativeHilbert_D0_curl_integral_eq_zero_of_flat {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (σ : ConeSmoothSection K HilbertSU2) (B : ConeSmoothOneForm K HilbertSU2)
    (hB : ∀ i : Fin 3, HasCompactSupport
      (fun p => B p (complementCoordinateFrame K z₀ p (Pi.single i 1)))) :
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
    let cross := fun p => nativeConeOneFormInner K nu z₀ p
      (nativeSmoothD0 cov hcov σ p) (nativeSmoothHodgeD1 K hnu.ne' z₀ cov hcov B p)
    Integrable cross (patchedConeMeasure K nu) ∧
      (∫ p, cross p ∂patchedConeMeasure K nu) = 0 := by
  dsimp only
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  have hzero : nativeSmoothHodgeD1 K hnu.ne' z₀ cov hcov
      (nativeSmoothD0 cov hcov σ) = 0 :=
    nativeHilbertHodgeD1_D0_eq_zero_of_flat K A hA hreg hflat hnu.ne' z₀ σ
  obtain ⟨_hleft, hcross, he⟩ :=
    nativeConeCurlGreen_integral K hnu z₀ A hA hreg B (nativeSmoothD0 cov hcov σ) hB
  refine ⟨hcross, ?_⟩
  change (∫ p, nativeConeOneFormInner K nu z₀ p (B p)
      (nativeSmoothHodgeD1 K hnu.ne' z₀ cov hcov (nativeSmoothD0 cov hcov σ) p)
      ∂patchedConeMeasure K nu) = _ at he
  rw [hzero] at he
  simpa [nativeConeOneFormInner] using he.symm

end KnotHolonomy.Handoff20261011.NativeFlatCoreCrossTerm
