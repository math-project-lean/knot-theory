import KnotHolonomy.ProofExecution20261113.OriginalPatchedConeFrameTransfersTheActualSignedJacobianToEveryOpenSubchart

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
open KnotHolonomy.ProofExecution20261113.OriginalPatchedConeFrameTransfersTheActualSignedJacobianToEveryOpenSubchart

namespace KnotHolonomy.ProofExecution20261113.OriginalFrameTransferInBothDirectionsPreservesEveryConullCoordinateSet

theorem the_true_open_subchart_transfer_preserves_integrability_both_ways_and_every_almost_everywhere_coordinate_identity :
  ∀ (K : Representative) (ν : ℝ), 0 < ν →
    let μ := patchedConeMeasure K ν
    let X := complementCoordinates K 1
    let U : Set R3 := complementCoordinateOpen K 1
    let e := patchedConeFrame K ν 1
    let M := fun p => (nativeFrameCoordinateRows K 1 p (e p)).transpose
    (∀ p, 0 < (M p).det) ∧ (∀ p, X p ∈ U) ∧
    (∀ (W : Set R3) (J : R3 → ℝ), IsOpen W → W ⊆ U →
      let f := fun p => W.indicator J (X p) * (M p).det
      (IntegrableOn J W ↔ Integrable f μ) ∧
      (IntegrableOn J W → (∫ x in W, J x) = ∫ p, f p ∂μ)) ∧
    ∀ P : R3 → Prop, (∀ᵐ x ∂volume.restrict U, P x) → ∀ᵐ p ∂μ, P (X p) := by
  intro K ν hν μ X U e M
  obtain ⟨hdet, hX, hback⟩ :=
    the_positive_physical_frame_transfers_every_integrable_signed_density_to_its_true_open_euclidean_subdomain_with_the_exact_jacobian
      K ν hν
  have htransfer (W : Set R3) (J : R3 → ℝ) (hW : IsOpen W) (hWU : W ⊆ U) :
      let F := fun p => W.indicator J (X p) * (M p).det
      (IntegrableOn J W ↔ Integrable F μ) ∧
      (IntegrableOn J W → (∫ x in W, J x) = ∫ p, F p ∂μ) := by
    intro F
    have hforward (hJ : IntegrableOn J W) : Integrable F μ := by
      let G := fun p => patchedConeVolumeRatio K ν 1 p • F p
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
            _ = _ := by
              have he : chartDensity (X p) * patchedConeVolumeRatio K ν 1 p * (M p).det = 1 :=
                (hdet p).2
              rw [he, one_mul]
        · have hw : x ∉ W := fun h => hx (hWU h)
          rw [complementCoordinateExtension_zero K 1 G hx, smul_zero, indicator_of_notMem hw]
      apply (patchedConeMeasure_integrable_iff K hν.ne' 1 F).mpr
      apply (complementMeasure_integrable_iff_coordinates K 1 G).mpr
      rw [hread]
      exact (integrable_indicator_iff hW.measurableSet).mpr hJ
    have hreverse (hF : Integrable F μ) :
        IntegrableOn J W ∧ (∫ x in W, J x) = ∫ p, F p ∂μ := by
      apply hback W J F hW hWU hF
      refine Eventually.of_forall fun p => ?_
      change (X p ∈ W → F p = J (X p) * (M p).det) ∧ (X p ∉ W → F p = 0)
      unfold F
      constructor
      · intro hw
        rw [indicator_of_mem hw]
      · intro hw
        rw [indicator_of_notMem hw, zero_mul]
    exact ⟨⟨hforward, fun h => (hreverse h).1⟩, fun h => (hreverse (hforward h)).2⟩
  refine ⟨fun p => (hdet p).1, hX, htransfer, ?_⟩
  intro P hP
  let E := {x : R3 | ¬ P x}
  let J := E.indicator (fun _ => (1 : ℝ))
  have hzero : J =ᵐ[volume.restrict U] 0 := by
    filter_upwards [hP] with x hx
    have hnot : x ∉ E := fun hn => hn hx
    exact indicator_of_notMem hnot _
  have hJ : IntegrableOn J U :=
    (integrable_zero R3 ℝ (volume.restrict U)).congr hzero.symm
  let F := fun p => U.indicator J (X p) * (M p).det
  have htr := htransfer U J (complementCoordinateOpen K 1).isOpen (Subset.refl U)
  have hF : Integrable F μ := htr.1.mp hJ
  have hval : (∫ p, F p ∂μ) = 0 := by
    rw [← htr.2 hJ, integral_congr_ae hzero]
    exact integral_zero _ _
  have hn : 0 ≤ᵐ[μ] F := by
    refine Eventually.of_forall fun p => ?_
    have hu : X p ∈ U := hX p
    change 0 ≤ U.indicator J (X p) * (M p).det
    rw [indicator_of_mem hu]
    apply mul_nonneg _ (hdet p).1.le
    by_cases hx : X p ∈ E
    · unfold J
      rw [indicator_of_mem hx]
      exact zero_le_one
    · unfold J
      rw [indicator_of_notMem hx]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hF).mp hval] with p hp
  by_contra he
  have hu : X p ∈ U := hX p
  have hx : X p ∈ E := he
  change U.indicator J (X p) * (M p).det = 0 at hp
  rw [indicator_of_mem hu] at hp
  unfold J at hp
  rw [indicator_of_mem hx, one_mul] at hp
  exact (hdet p).1.ne' hp

end KnotHolonomy.ProofExecution20261113.OriginalFrameTransferInBothDirectionsPreservesEveryConullCoordinateSet
