import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeOrientation
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeBochner
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeVolumeCoordinates
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeOrientedIntegral
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoframe
import Mathlib.LinearAlgebra.Matrix.Adjugate

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold
open scoped _root_.Topology ContDiff Manifold Matrix BigOperators ENNReal NNReal
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SphereIntegration
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17200000
set_option synthInstance.maxHeartbeats 660000
set_option maxRecDepth 13000

namespace KnotHolonomy.ProofExecution20261113.OriginalPatchedConeFrameTransfersTheActualSignedJacobianToEveryOpenSubchart

theorem the_positive_physical_frame_transfers_every_integrable_signed_density_to_its_true_open_euclidean_subdomain_with_the_exact_jacobian :
  ∀ (K : Representative) (ν : ℝ), 0 < ν →
    let μ := patchedConeMeasure K ν
    let X := complementCoordinates K 1
    let U : Set R3 := complementCoordinateOpen K 1
    let e := patchedConeFrame K ν 1
    let M := fun p => (nativeFrameCoordinateRows K 1 p (e p)).transpose
    (∀ p, 0 < (M p).det ∧
      chartDensity (X p) * patchedConeVolumeRatio K ν 1 p * (M p).det = 1) ∧
    (∀ p, X p ∈ U) ∧
    ∀ (W : Set R3) (J : R3 → ℝ) (f : Complement K → ℝ),
      IsOpen W → W ⊆ U → Integrable f μ →
      (∀ᵐ p ∂μ, (X p ∈ W → f p = J (X p) * (M p).det) ∧ (X p ∉ W → f p = 0)) →
      IntegrableOn J W ∧ (∫ x in W, J x) = ∫ p, f p ∂μ := by
  intro K ν hν μ X U e M
  have hdet (p : Complement K) : 0 < (M p).det ∧
      chartDensity (X p) * patchedConeVolumeRatio K ν 1 p * (M p).det = 1 := by
    unfold M
    rw [Matrix.det_transpose]
    refine ⟨patchedConeFrame_coordinateRows_det_pos K hν.ne' 1 p, ?_⟩
    have hv := patchedConeFrame_volume_coefficient_one K hν.ne' 1 p
    rw [nativeOutwardFirstRows_det K 1] at hv
    calc
      _ = patchedConeVolumeRatio K ν 1 p *
          ((nativeFrameCoordinateRows K 1 p (e p)).det * chartDensity (X p)) := by ring
      _ = 1 := hv
  refine ⟨hdet, complementCoordinates_mem K 1, ?_⟩
  intro W J f hW hWU hf hae
  let F := fun p => W.indicator J (X p) * (M p).det
  have he : f =ᵐ[μ] F := by
    filter_upwards [hae] with p hp
    unfold F
    by_cases hw : X p ∈ W
    · rw [indicator_of_mem hw, hp.1 hw]
    · rw [indicator_of_notMem hw, zero_mul, hp.2 hw]
  have hF : Integrable F μ := hf.congr he
  let G := fun p => patchedConeVolumeRatio K ν 1 p • F p
  obtain ⟨hG, hFG⟩ := patchedConeMeasure_integral_of_integrable K hν.ne' 1 F hF
  obtain ⟨hcoord, hval⟩ := complementMeasure_integral_coordinates_of_integrable K 1 G hG
  have hread : (fun x : R3 => chartDensity x • complementCoordinateExtension K 1 G x) =
      W.indicator J := by
    funext x
    by_cases hx : x ∈ U
    · let p := (complementCoordinateDiffeomorph K 1).symm ⟨x, hx⟩
      have hxp : complementCoordinates K 1 p = x :=
        complementCoordinates_parametrization K 1 ⟨x, hx⟩
      rw [← hxp, complementCoordinateExtension_apply]
      change chartDensity (X p) * (patchedConeVolumeRatio K ν 1 p *
        (W.indicator J (X p) * (M p).det)) = W.indicator J (X p)
      calc
        _ = (chartDensity (X p) * patchedConeVolumeRatio K ν 1 p * (M p).det) *
            W.indicator J (X p) := by ring
        _ = _ := by rw [(hdet p).2, one_mul]
    · have hw : x ∉ W := fun h => hx (hWU h)
      rw [complementCoordinateExtension_zero K 1 G hx, smul_zero, indicator_of_notMem hw]
  rw [hread] at hcoord hval
  refine ⟨(integrable_indicator_iff hW.measurableSet).mp hcoord, ?_⟩
  rw [← integral_indicator hW.measurableSet]
  exact hval.symm.trans (hFG.symm.trans (integral_congr_ae he.symm))

end KnotHolonomy.ProofExecution20261113.OriginalPatchedConeFrameTransfersTheActualSignedJacobianToEveryOpenSubchart
